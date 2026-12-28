# frozen_string_literal: true
require "json"
require "prism"
require_relative "gen_audit"
module RailsFormal
  # W82: independent Prism/YARV checks for class_eval/module_eval constant
  # scoping and exception-variable rescue bodies that do not inspect messages.
  class GenEvalMetaprog
    MODEL = File.read(File.expand_path("../../Rails/GenEvalMetaprog.lean", __dir__), encoding: "UTF-8").freeze
    EVAL_METHODS = %i[class_eval module_eval].freeze
    EXCEPTION_TAGS = {
      "ZeroDivisionError" => 0, "ArgumentError" => 1, "TypeError" => 2,
      "RuntimeError" => 3, "NameError" => 4, "NoMethodError" => 5,
      "IOError" => 6, "RangeError" => 7, "KeyError" => 8, "IndexError" => 9
    }.freeze
    OPAQUE_METHODS = %i[message backtrace full_message cause inspect to_s].freeze
    def self.audit(source, path, dir, compiled: nil)
      scan = new; scan.scan(source, path, compiled: compiled); scan.results(dir)
    end
    def scan(source, path, compiled: nil)
      @path = path
      @classes = {}
      @consts = Hash.new { |h, k| h[k] = {} }
      @sites = []
      @parse_error = nil
      @compiled = compiled
      parsed = Prism.parse(source)
      unless parsed.success?
        @parse_error = "source_syntax_error"; return
      end
      collect(parsed.value, [])
      @classes.each_value do |info|
        next unless info[:parent_ref]
        info[:parent] = resolve_class_ref(info[:parent_ref], info[:lexical])
      end
      collect_sites(parsed.value, [])
      @compiled ||= RubyVM::InstructionSequence.compile(source, path, path, 1)
    rescue SyntaxError, ArgumentError, EncodingError => e
      @parse_error = "source_compile_error:#{e.class}"
    end
    def results(dir)
      return [unknown_row(nil, @parse_error)] if @parse_error
      @sites.each_with_index.map do |site, index|
        row = base_row(site)
        proof = catch(:unknown) { build_certificate(site, row) }
        if String === proof
          verified = GenAudit.verify(dir, "eval_metaprog_#{index}.lean", proof)
          row.merge!("certificate" => verified["file"], "sha256" => verified["sha256"],
                     "status" => verified["status"])
          row["diagnostic"] = verified["diagnostic"] if verified["diagnostic"]
        else
          row["reason"] = proof.to_s
        end
        row
      end
    end
    private
    def base_row(site)
      {"kind" => site ? site[:kind].to_s : "unknown", "line" => site && site[:line],
       "status" => "unknown", "whole_program" => "unknown",
       "unexecuted_branch_reachability" => "unknown", "arbitrary_eval_soundness" => "unknown"}
    end
    def unknown_row(site, reason) = base_row(site).merge("reason" => reason.to_s)
    def fail_unknown(reason) = throw(:unknown, reason)
    def shape!(ok, reason)
      fail_unknown(reason) unless ok
    end
    def const_ref(node)
      case node
      when Prism::ConstantReadNode then node.name.to_s
      when Prism::ConstantPathNode
        text = node.slice.delete_prefix("::")
        text.match?(/\A[A-Z]\w*(?:::[A-Z]\w*)*\z/) ? text : nil
      end
    end
    def qualify(lexical, name)
      name.include?("::") ? name : (lexical.empty? ? name : "#{lexical.last}::#{name}")
    end
    def collect(node, lexical)
      return unless node
      case node
      when Prism::ClassNode, Prism::ModuleNode
        name = const_ref(node.constant_path)
        return unless name
        path = qualify(lexical, name)
        parent_ref = node.is_a?(Prism::ClassNode) && node.superclass ? const_ref(node.superclass) : nil
        @classes[path] = {parent_ref: parent_ref, lexical: lexical.dup}
        Array(node.body&.compact_child_nodes).each { |child| collect(child, lexical + [path]) }
        return
      when Prism::ConstantWriteNode
        if !lexical.empty? && Prism::IntegerNode === node.value
          @consts[lexical.last][node.name.to_s] = node.value.value
        end
      end
      node.compact_child_nodes.each { |child| collect(child, lexical) }
    end
    def resolve_class_ref(ref, lexical)
      return nil unless ref
      return ref if @classes.key?(ref) && ref.include?("::")
      lexical.reverse_each do |prefix|
        candidate = "#{prefix}::#{ref}"
        return candidate if @classes.key?(candidate)
      end
      @classes.key?(ref) ? ref : nil
    end
    def collect_sites(node, lexical)
      return unless node
      if Prism::ClassNode === node || Prism::ModuleNode === node
        name = const_ref(node.constant_path)
        if name
          path = qualify(lexical, name)
          Array(node.body&.compact_child_nodes).each { |child| collect_sites(child, lexical + [path]) }
          return
        end
      end
      if Prism::CallNode === node && EVAL_METHODS.include?(node.name)
        @sites << {kind: :class_eval, node: node, lexical: lexical.dup, line: node.location.start_line}
      elsif Prism::BeginNode === node && node.rescue_clause&.reference
        @sites << {kind: :rescue, node: node, clause: node.rescue_clause,
                   lexical: lexical.dup, line: node.rescue_clause.location.start_line}
      end
      node.compact_child_nodes.each { |child| collect_sites(child, lexical) }
    end
    def build_certificate(site, row)
      site[:kind] == :rescue ? build_rescue_certificate(site, row) : build_eval_certificate(site, row)
    end
    def build_eval_certificate(site, row)
      call = site[:node]
      target_ref = call.receiver && const_ref(call.receiver)
      shape!(target_ref, :unsupported_eval_receiver)
      target = resolve_class_ref(target_ref, site[:lexical])
      shape!(target && @classes.key?(target), :unresolved_target_class)
      shape!(!(call.block && call.arguments), :unsupported_eval_call)
      row["target"] = target
      row["eval_method"] = call.name.to_s
      if call.block then build_block_certificate(site, row, call, target)
      else build_string_certificate(site, row, call, target) end
    end
    def parse_add_expression(body, params, method_name)
      required = params&.requireds
      shape!(params && required && required.size == 1 &&
             params.child_nodes.compact == required &&
             Prism::RequiredParameterNode === required.first &&
             required.first.name == :x, :unsupported_method_parameters)
      shape!(Prism::StatementsNode === body && body.body.one?, :unsupported_method_body)
      expr = body.body.first
      shape!(Prism::CallNode === expr && expr.name == :+ && !expr.block &&
             !expr.safe_navigation? && Prism::LocalVariableReadNode === expr.receiver &&
             expr.receiver.name == :x, :unsupported_method_expression)
      args = expr.arguments&.arguments
      shape!(args && args.one? && Prism::ConstantReadNode === args.first, :unsupported_constant_expression)
      [method_name, args.first.name.to_s]
    end
    def parse_string_method(text)
      shape!(String === text && text.valid_encoding? && text.bytesize <= 4096, :invalid_string_argument)
      parsed = Prism.parse("class W82Tmp\n#{text}\nend")
      shape!(parsed.success?, :string_syntax_error)
      klass = parsed.value.statements&.body&.first
      shape!(Prism::ClassNode === klass, :string_class_shape)
      stmts = klass.body
      shape!(Prism::StatementsNode === stmts && stmts.body.one? &&
             Prism::DefNode === stmts.body.first, :string_method_shape)
      defn = stmts.body.first
      parse_add_expression(defn.body, defn.parameters, defn.name.to_s)
    end
    def parse_block_method(call)
      blk = call.block
      shape!(Prism::BlockNode === blk, :unsupported_block_shape)
      outer_params = blk.parameters
      shape!(outer_params.nil? || (Prism::BlockParametersNode === outer_params &&
             outer_params.parameters.nil?), :unsupported_block_parameters)
      stmts = blk.body
      shape!(Prism::StatementsNode === stmts && stmts.body.one?, :unsupported_block_body)
      call2 = stmts.body.first
      shape!(Prism::CallNode === call2 && call2.name == :define_method &&
             call2.receiver.nil? && !call2.safe_navigation?, :unsupported_block_call)
      args = call2.arguments&.arguments
      shape!(args && args.one? && Prism::SymbolNode === args.first, :unsupported_define_method)
      method_name = args.first.unescaped
      inner = call2.block
      shape!(Prism::BlockNode === inner, :missing_method_block)
      bp = inner.parameters
      params = Prism::BlockParametersNode === bp ? bp.parameters : bp
      parse_add_expression(inner.body, params, method_name)
    end
    def resolve_target_const(target, name)
      direct = @consts[target][name]
      return {direct: direct, value: direct, found: :target} if direct
      seen = {target => true}
      parent = @classes[target][:parent]
      while parent && @classes.key?(parent) && !seen[parent]
        return {direct: nil, value: @consts[parent][name], found: :parent} if @consts[parent].key?(name)
        seen[parent] = true
        parent = @classes[parent][:parent]
      end
      {direct: nil, found: nil}
    end
    def resolve_lexical_const(lexical, name)
      path = lexical.reverse.find { |candidate| @consts[candidate].key?(name) }
      path && @consts[path][name]
    end
    def each_iseq(value, &block)
      return unless Array === value
      if value.first == "YARVInstructionSequence/SimpleDataFormat"
        yield value; each_iseq(value[12], &block); each_iseq(value[13], &block)
      else
        value.each { |child| each_iseq(child, &block) }
      end
    end
    def instruction_arrays(list) = Array(list).select { |item| Array === item }
    def validate_add_ops!(ops, constant_name)
      shape!(ops.size == 4, :yarv_method_shape)
      shape!(%i[getlocal_WC_0 getlocal].include?(ops[0].first), :yarv_local_load)
      lookup = ops[1]
      shape!(lookup.first == :opt_getconstant_path && Array(lookup[1]).last.to_s == constant_name,
             :yarv_constant_lookup)
      add = ops[2]
      valid_add = (add.first == :opt_plus) ||
                  (add.first == :opt_send_without_block && Hash === add[1] && add[1][:mid] == :+) ||
                  (add.first == :send && Hash === add[1] && add[1][:mid] == :+)
      shape!(valid_add, :yarv_add)
      shape!(ops[3] == [:leave], :yarv_leave)
    end
    def compile_method_yarv(text, method_name, constant_name)
      wrapper = "class W82Tmp\n#{text}\nend\n"
      iseq = RubyVM::InstructionSequence.compile(wrapper, @path, @path, 1)
      seqs = []
      each_iseq(iseq.to_a) { |seq| seqs << seq if seq[9] == :method && seq[5] == method_name }
      shape!(seqs.size == 1, :yarv_method_count)
      ops = instruction_arrays(seqs.first[13])
      validate_add_ops!(ops, constant_name)
      ops
    rescue SyntaxError, ArgumentError, EncodingError
      fail_unknown(:yarv_compile_error)
    end
    def compile_block_yarv(constant_name)
      iseq = RubyVM::InstructionSequence.compile("proc { |x| x + K }", @path, @path, 1)
      seqs = []
      each_iseq(iseq.to_a) do |seq|
        seqs << seq if seq[9] == :block && Array(seq[10]) == [:x]
      end
      shape!(seqs.size == 1, :yarv_block_count)
      ops = instruction_arrays(seqs.first[13])
      validate_add_ops!(ops, constant_name)
      ops
    rescue SyntaxError, ArgumentError, EncodingError
      fail_unknown(:yarv_compile_error)
    end
    def table_def(name, const_name, value)
      return "def #{name} : ConstTable := fun _ => none" if value.nil?
      "def #{name} : ConstTable := fun s => if s = #{lean_string(const_name)} then some (#{value} : Int) else none"
    end
    def lean_string(value) = JSON.generate(value.to_s)
    def yarv_term(resolved) = "[.loadArg, .pushConst (#{resolved} : Int), .optAdd, .leave]"
    def build_string_certificate(site, row, call, target)
      args = call.arguments&.arguments
      shape!(args && args.one?, :unsupported_eval_arguments)
      arg = args.first
      fail_unknown(:dynamic_string_argument) unless Prism::StringNode === arg
      text = arg.unescaped
      method_name, const_name = parse_string_method(text)
      resolved = resolve_target_const(target, const_name)
      fail_unknown(:unresolved_constant) unless resolved[:found]
      compile_method_yarv(text, method_name, const_name)
      lexical_value = resolve_lexical_const(site[:lexical], const_name)
      value = resolved[:value]
      row.merge!("scope" => "string_target_scope", "mode" => "string", "method" => method_name,
                 "constant" => const_name, "resolved_value" => value,
                 "constant_origin" => resolved[:found].to_s)
      target_table = table_def("targetTable", const_name, resolved[:direct])
      parent_table = table_def("parentTable", const_name, resolved[:found] == :parent ? value : nil)
      lexical_table = table_def("lexicalTable", const_name, lexical_value)
      scope_proof = if resolved[:found] == :target
                      <<~LEAN
                        theorem siteScope :
                            resolveConst .stringEval lexicalTable targetTable parentTable #{lean_string(const_name)} =
                              some (#{value} : Int) := by
                          exact string_class_eval_uses_target_const lexicalTable targetTable parentTable
                            #{lean_string(const_name)} (#{value} : Int) (by decide)
                      LEAN
                    else
                      <<~LEAN
                        theorem siteScope :
                            resolveConst .stringEval lexicalTable targetTable parentTable #{lean_string(const_name)} =
                              some (#{value} : Int) := by
                          exact string_class_eval_falls_back_to_parent lexicalTable targetTable parentTable
                            #{lean_string(const_name)} (#{value} : Int) (by decide) (by decide)
                      LEAN
                    end
      <<~LEAN
        #{MODEL}
        open GenEvalMetaprog
        set_option maxRecDepth 8192
        #{lexical_table}
        #{target_table}
        #{parent_table}
        def observedYarvIns : List YarvIns := #{yarv_term(value)}
        theorem observedYarvTranslation : observedYarvIns = compileAddConst (#{value} : Int) := by rfl
        #{scope_proof}
        theorem siteMethodCorrespondence (x : Int) :
            evalAddWithResolved x
                (resolveConst .stringEval lexicalTable targetTable parentTable #{lean_string(const_name)}) =
              runYarv x (compileAddConst (#{value} : Int)) [] := by
          rw [siteScope]
          simp [evalAddWithResolved, compileAddConst, runYarv]
      LEAN
    end
    def build_block_certificate(site, row, call, target)
      method_name, const_name = parse_block_method(call)
      lexical_value = resolve_lexical_const(site[:lexical], const_name)
      fail_unknown(:unresolved_lexical_constant) unless lexical_value
      compile_block_yarv(const_name)
      target_direct = @consts[target][const_name]
      row.merge!("scope" => "block_lexical_scope", "mode" => "block", "method" => method_name,
                 "constant" => const_name, "resolved_value" => lexical_value,
                 "constant_origin" => "lexical")
      row["target_value"] = target_direct if target_direct
      lexical_table = table_def("lexicalTable", const_name, lexical_value)
      target_table = table_def("targetTable", const_name, target_direct)
      parent_table = table_def("parentTable", const_name, nil)
      divergence = if target_direct && target_direct != lexical_value
                     <<~LEAN
                       theorem siteScopeDivergence :
                           resolveConst .stringEval lexicalTable targetTable parentTable #{lean_string(const_name)} =
                             some (#{target_direct} : Int) ∧
                           resolveConst .blockEval lexicalTable targetTable parentTable #{lean_string(const_name)} =
                             some (#{lexical_value} : Int) ∧
                           (#{target_direct} : Int) ≠ #{lexical_value} := by
                         exact ⟨by decide, by decide, by decide⟩
                     LEAN
                   else
                     ""
                   end
      <<~LEAN
        #{MODEL}
        open GenEvalMetaprog
        set_option maxRecDepth 8192
        #{lexical_table}
        #{target_table}
        #{parent_table}
        def observedYarvIns : List YarvIns := #{yarv_term(lexical_value)}
        theorem observedYarvTranslation : observedYarvIns = compileAddConst (#{lexical_value} : Int) := by rfl
        theorem siteScope :
            resolveConst .blockEval lexicalTable targetTable parentTable #{lean_string(const_name)} =
              some (#{lexical_value} : Int) := by
          exact block_class_eval_uses_lexical_const lexicalTable targetTable parentTable
            #{lean_string(const_name)} (#{lexical_value} : Int) (by decide)
        #{divergence}
        theorem siteMethodCorrespondence (x : Int) :
            evalAddWithResolved x
                (resolveConst .blockEval lexicalTable targetTable parentTable #{lean_string(const_name)}) =
              runYarv x (compileAddConst (#{lexical_value} : Int)) [] := by
          rw [siteScope]
          simp [evalAddWithResolved, compileAddConst, runYarv]
      LEAN
    end
    def find_opaque_message!(node)
      return unless node
      fail_unknown(:opaque_exception_message) if Prism::CallNode === node && OPAQUE_METHODS.include?(node.name)
      node.compact_child_nodes.each { |child| find_opaque_message!(child) }
    end
    def parse_rescue_body(clause)
      statements = clause.statements
      find_opaque_message!(statements)
      body = Prism::StatementsNode === statements ? statements.body : []
      shape!(body.size == 1, :unsupported_rescue_body)
      expr = body.first
      return {lean: ".constInt (#{expr.value} : Int)", kind: :const, value: expr.value} if Prism::IntegerNode === expr
      shape!(Prism::IfNode === expr && Prism::ElseNode === expr.subsequent &&
             Prism::IntegerNode === expr.statements&.body&.first &&
             Prism::IntegerNode === expr.subsequent.statements&.body&.first &&
             expr.statements.body.size == 1 && expr.subsequent.statements.body.size == 1,
             :unsupported_rescue_body)
      tag = predicate_class_tag(expr.predicate)
      shape!(tag, :unsupported_rescue_predicate)
      hit = expr.statements.body.first.value
      miss = expr.subsequent.statements.body.first.value
      {lean: ".usesClassTagOnly #{tag} (#{hit} : Int) (#{miss} : Int)",
       kind: :class_tag, tag: tag, hit: hit, miss: miss}
    end
    def constant_exception_tag(node)
      ref = const_ref(node); ref && EXCEPTION_TAGS[ref]
    end
    def predicate_class_tag(node)
      return nil unless Prism::CallNode === node && !node.block
      recv = node.receiver; args = node.arguments&.arguments
      if node.name == :is_a? && Prism::LocalVariableReadNode === recv && args&.one?
        constant_exception_tag(args.first)
      elsif node.name == :== && Prism::CallNode === recv && recv.name == :class && recv.arguments.nil? &&
            Prism::LocalVariableReadNode === recv.receiver && args&.one?
        constant_exception_tag(args.first)
      end
    end
    def rescue_iseq_for(line)
      candidates = []
      each_iseq(@compiled.to_a) { |seq| candidates << seq if seq[9] == :rescue && seq[4]&.dig(:code_location) }
      exact = candidates.select { |seq| seq[4][:code_location][0] == line }
      shape!(exact.size == 1, :yarv_rescue_match); exact.first
    end
    def small_int(op)
      return op[1] if op.first == :putobject && Integer === op[1]
      return 0 if op.first == :putobject_INT2FIX_0_
      return 1 if op.first == :putobject_INT2FIX_1_
      nil
    end
    def yarv_rescue_body(clause, line, parsed)
      seq = rescue_iseq_for(line)
      ops = instruction_arrays(seq[13])
      const_op = ops.find { |op| op.first == :opt_getconstant_path && Array(op[1]).last.to_s == "ZeroDivisionError" }
      shape!(const_op, :yarv_rescue_exception)
      shape!(ops.any? { |op| op.first == :checkmatch }, :yarv_rescue_checkmatch)
      bind_idx = ops.find { |op| op.first == :setlocal_WC_1 }
      shape!(bind_idx, :yarv_rescue_binding)
      uses = ops.select { |op| op.first == :getlocal_WC_1 }
      shape!(uses.empty? || uses.all? { |op| op[1] == bind_idx[1] }, :yarv_rescue_variable_read)
      body_ops = ops.drop_while { |op| !(op.first == :setlocal_WC_1) }
      values = body_ops.filter_map { |op| small_int(op) }
      tag = constant_exception_tag(clause.exceptions&.first)
      shape!(tag, :yarv_rescue_tag)
      case parsed[:kind]
      when :const
        shape!(values == [parsed[:value]], :yarv_rescue_literal_mismatch)
        {lean: ".constInt (#{values.first} : Int)", tag: tag}
      when :class_tag
        shape!(values == [parsed[:hit], parsed[:miss]], :yarv_rescue_branch_mismatch)
        shape!(tag == parsed[:tag], :yarv_rescue_tag_mismatch)
        {lean: ".usesClassTagOnly #{tag} (#{values[0]} : Int) (#{values[1]} : Int)", tag: tag}
      end
    end
    def build_rescue_certificate(site, row)
      clause = site[:clause]
      shape!(clause.subsequent.nil?, :unsupported_multiple_rescues)
      exceptions = Array(clause.exceptions)
      shape!(exceptions.size == 1, :unsupported_rescue_exceptions)
      tag = constant_exception_tag(exceptions.first)
      shape!(tag, :unsupported_rescue_exception_class)
      parsed = parse_rescue_body(clause)
      yarv = yarv_rescue_body(clause, site[:line], parsed)
      row.merge!("scope" => "rescue_variable_class_tag", "exception_class" => "ZeroDivisionError",
                 "class_tag" => tag, "exception_variable" => clause.reference.name.to_s)
      row["resolved_value"] = parsed[:kind] == :class_tag ? parsed[:hit] : parsed[:value]
      value_proof = if parsed[:kind] == :const
                      <<~LEAN
                        theorem siteRescueValue :
                            evalRescueBody observedYarvRescueBody (ExInfo.mk #{tag} "m1") =
                              (#{parsed[:value]} : Int) := by rfl
                      LEAN
                    else
                      <<~LEAN
                        theorem siteRescueHit :
                            evalRescueBody observedYarvRescueBody (ExInfo.mk #{tag} "m1") =
                              (#{parsed[:hit]} : Int) := by rfl
                        theorem siteRescueMiss :
                            evalRescueBody observedYarvRescueBody (ExInfo.mk #{tag + 1} "m1") =
                              (#{parsed[:miss]} : Int) := by rfl
                      LEAN
                    end
      <<~LEAN
        #{MODEL}
        open GenEvalMetaprog
        set_option maxRecDepth 8192
        def prismRescueBody : RescueBody := #{parsed[:lean]}
        def observedYarvRescueBody : RescueBody := #{yarv[:lean]}
        def observedYarvClassTag : Nat := #{yarv[:tag]}
        theorem yarvRescueBodyMatches : observedYarvRescueBody = prismRescueBody := by rfl
        theorem yarvRescueTagMatches : observedYarvClassTag = #{tag} := by rfl
        #{value_proof}
        theorem siteMessageNoninterference (m1 m2 : String) :
            evalRescueBody observedYarvRescueBody (ExInfo.mk #{tag} m1) =
            evalRescueBody observedYarvRescueBody (ExInfo.mk #{tag} m2) :=
          rescue_var_message_noninterference observedYarvRescueBody _ _ rfl
      LEAN
    end
  end
end
