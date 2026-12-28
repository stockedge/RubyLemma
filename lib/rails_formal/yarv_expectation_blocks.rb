# frozen_string_literal: true
require_relative "yarv_value_expectations"
require_relative "yarv_matcher_inputs"
require_relative "yarv_ensure"

module RailsFormal
  # Select an actual expect block from the compiled file, without running it.
  class YarvExpectationBlocks
    include YarvValueExpectations
    include YarvMatcherInputs
    B = YarvSourceBridge

    def initialize(source)
      program = RubyVM::InstructionSequence.compile(source,"<spec>","<spec>",1,
        inline_const_cache:false,peephole_optimization:false,specialized_instruction:true)
      @digest = Digest::SHA256.hexdigest(program.to_binary)
      @blocks = {}
      @value_calls = {}
      @parent_updates = {}
      @binding_exports = {}
      visit(program)
    end

    def visit(program)
      seq = program.to_a
      ids = seq.fetch(4).fetch(:node_ids)
      raw = seq.fetch(13)
      offsets = raw.each_index.select { |i| Array === raw[i] }
      code = raw.grep(Array)
      raise ArgumentError unless ids.size == code.size
      code.each_with_index do |(op,meta,child),pc|
        if op == :opt_send_without_block && %i[to not_to to_not matches? does_not_match? new].include?(meta[:mid])
          id = ids.fetch(pc)
          raise ArgumentError if @value_calls.key?(id)
          @value_calls[id] = [code,ids,pc,raw,offsets,seq.fetch(10)]
        end
        next unless op == :send && meta == {mid: :expect,flag:4,orig_argc:0} && Array === child
        id = child.fetch(4).fetch(:node_id)
        raise ArgumentError if @blocks.key?(id)
        @blocks[id] = child
      end
      program.each_child { |child| visit(child) }
    end

    def exception_state(row,outer,code)
      if outer
        instructions,ids,last = @value_calls.fetch(outer.node_id)
        start,send_at = ids.each_index.select { |i| ids[i] == outer.receiver.node_id }
        raise ArgumentError unless start && send_at == start+1 && send_at < last &&
          instructions[start] == [:putself] &&
          instructions[send_at] == [:send,{mid: :expect,flag:4,orig_argc:0},code]
      end
      local_state(row,outer)
    end

    def certificate(row,index)
      return matcher_certificate(row,index) if row.key?(:matcher_call)
      return value_certificate(row,index) if row.key?(:value_call)
      block = row.delete(:block)
      code = @blocks.fetch(block.node_id)
      outer = row.delete(:outer_call)
      history = row[:history]
      scope,captures,defs,checks,initial = exception_state(row,outer,code)
      locals = block.locals
      raise ArgumentError unless (captures & locals).empty?
      locals.each_with_index { |name,i| scope[name] = [captures.size+i,nil] }
      statements = YarvEnsure.block_statements(block.body)
      if captures.any? { |name| Integer === scope.fetch(name)[2] } || statements.any? { |stmt| YarvLiteralEval.capture?(stmt) }
        # Check initialization along the selected execution even when no
        # later expectation asks for a replay of this block.
        begin
          YarvMatcherInputs.replay_block(block.body,YarvMatcherInputs.environment(history || []))
        rescue YarvMatcherInputs::ArithmeticFault => fault
          # A later cleanup fault must not hide an unsupported read.
          cause = fault.cause
          while cause
            raise ArgumentError unless YarvMatcherInputs::ArithmeticFault === cause
            cause = cause.cause
          end
          # The certificate below checks the actual fault and final frame.
        end
      end
      scripts = YarvLiteralEval.parent_scripts(scope, captures)
      changed = YarvMatcherInputs.parent_targets(block.body,captures,scripts)
      changed.each do |name|
        raise ArgumentError unless outer && captures.include?(name) && scope.fetch(name)[1] == :int
      end
      writable = !changed.empty?
      predicate = false
      if statements.any? { |s| Prism::WhileNode === s || Prism::UntilNode === s || Prism::BeginNode === s }
        raise ArgumentError unless outer
        if code.fetch(12).any? { |entry| %i[ensure rescue].include?(entry[0]) }
          inherited = {}
          history&.each { |stmt| inherited.merge!(@binding_exports.fetch(stmt.node_id,{})) }
          handler = YarvEnsure.compile(statements,scope,captures,locals,code,inherited:inherited.keys)
          locals = handler.expanded.fetch(10)
          loop_term = handler.term
        else
          loop_term = B.loop_plan(statements,scope.dup,captures)
        end
      else
        begin
          tree = B.block_sequence(statements,scope,captures,true)
        rescue ArgumentError
          predicate = true
          tree = B.block_sequence(statements,scope,captures,:predicate)
        end
      end
      raw = handler&.raw || B.check_block(code,[],branches:true,locals:locals,captures:captures.size,
                                        writable:writable,integer_unary:true)
      imported = B::IMPORT.import_block(handler&.expanded || code,[],block.body.slice,captures:captures,writable:writable,
                                       literal_raises:!!handler,integer_unary:true)
      instructions = imported.fetch("instructions")
      ns = "Expression#{index}"
      row.merge!("definition"=>ns,"node_id"=>block.node_id,"iseq_sha256"=>@digest,
        "instructions"=>instructions,"runtime"=>imported.fetch("runtime"))
      row["captures"] = captures.map(&:to_s) if outer
      if loop_term
        row["source_step_limit"] = LOOP_STEPS
        row["vm_step_limit"] = LOOP_STEPS * instructions.length
        if writable
          row["parent_writes"] = changed.map(&:to_s)
          @parent_updates[outer.node_id] = [ns,initial,scope.slice(*changed)]
        end
        decoder = "#{writable ? 'decodeWritableClosure' : 'decodeClosure'} #{captures.size} #{locals.size}"
        evidence = checks.each_index.map { |i| "write#{i}" }
        runner = handler ? "runWithEnsure emitted entry" : "runWithLocals emitted"
        stable = handler ? "runWithEnsure_raised_more _ _ _ _ _ _ _ _ hit" : "runWithLocals_raised_more _ _ _ _ _ _ _ hit"
        if handler
          @binding_exports[outer.node_id] = handler.private_slots.transform_values { |slot| [ns,slot] }
          inherited.each_with_index do |(key,(prior,src)),i|
            dst = handler.private_slots.fetch(key)
            restored = "restored#{i}"
            defs << "def #{restored} := updateLocal #{initial} #{dst} (#{prior}.env #{src})"
            checks << "#{prior}.holds"
            evidence << "#{prior}.checked"
            checks << "(#{restored} #{dst} = #{prior}.env #{src} ∧ ∀ j, j ≠ #{dst} → #{restored} j = #{initial} j)"
            evidence << "restore_binding_slot #{initial} #{prior}.env #{dst} #{src}"
            initial = restored
          end
          checks += handler.claims
          evidence += ["rfl"] * handler.claims.size
          row["ensure_handler"] = true if handler.cleanup
          if handler.rescues
            runner = "runWithRescue emitted entry recoveryEntry"
            stable = "runWithRescue_raised_more _ _ _ _ _ _ _ _ _ hit"
            row["rescue_handler"] = "ZeroDivisionError"
          end
        end
        checks += ["#{decoder} rawBlock = some emitted", "emitted = sourcePlan.lower 0 false ++ [.leave]",
          'sourceRun.1 = .raised "ZeroDivisionError"', "#{runner} fuel 0 [] closedEnv = sourceRun",
          "(∀ extra, #{runner} (fuel + extra) 0 [] closedEnv = (.raised \"ZeroDivisionError\",env))",
          "∀ extra, LoopPlan.run (#{LOOP_STEPS} + extra) [sourcePlan] closedEnv = sourceRun"]
        return <<~LEAN
          namespace #{ns}
          open Rails.CrubyYarvSemantics
          #{defs.join("\n")}
          def closedEnv : Nat → YarvVal := #{initial}
          #{handler&.definitions}
          def sourcePlan : LoopPlan := #{loop_term}
          def sourceRun := LoopPlan.run #{LOOP_STEPS} [sourcePlan] closedEnv
          def env := sourceRun.2
          def fuel : Nat := #{row["vm_step_limit"]}
          def emitted : List YarvInstr := [#{instructions.map { |i| B::IMPORT.lean_instr(i) }.join(", ")}]
          #{B.proc_block_declaration(raw)}
          def raises : Prop := #{checks.join(" ∧\n  ")}
          abbrev holds := raises
          set_option maxRecDepth 4096 in
          theorem checked : raises := by
            have src := Eq.refl sourceRun
            change sourceRun = (.raised "ZeroDivisionError",env) at src
            have hit : #{runner} fuel 0 [] closedEnv = (.raised "ZeroDivisionError",env) := by rfl
            exact ⟨#{(evidence + %w[rfl rfl rfl hit]).join(",")},#{stable},
              fun n => (LoopPlan.raised_more #{LOOP_STEPS} [sourcePlan] closedEnv env _ src n).trans src.symm⟩
          end #{ns}
          def check#{index} : Prop := #{ns}.raises
          theorem case#{index} : check#{index} := #{ns}.checked
        LEAN
      end
      body = B.branch_outcome_proof(tree,instructions,raw,locals.size+captures.size,captures.size,
        captures:(captures.size if outer),predicate:predicate,writable:writable)
      decoder = outer ? "decodeClosure #{captures.size} #{locals.size}" : "decodeProc #{locals.size}"
      decoder = "decodeWritableClosure #{captures.size} #{locals.size}" if writable
      lowering = B.outcome_lowering(tree)
      claims = checks + ["#{decoder} rawBlock = some emitted","emitted = #{lowering} ++ [.leave]",
        "sourcePlan.denote closedEnv = none",'evalYarv emitted.length emitted closedEnv = .raised "ZeroDivisionError"']
      evidence = checks.each_index.map { |i| "write#{i}" } + %w[decodedBlock emittedMatches fault run]
      if writable
        row["parent_writes"] = changed.map(&:to_s)
        @parent_updates[outer.node_id] = [ns,initial,scope.slice(*changed)]
        claims << 'runWithLocals emitted emitted.length 0 [] closedEnv = (.raised "ZeroDivisionError", env)'
        evidence << "rfl"
      end
      <<~LEAN
        namespace #{ns}
        #{body}
        #{defs.join("\n")}
        def closedEnv : Nat → YarvVal := #{initial}
        #{'def env := sourcePlan.finalEnv closedEnv' if writable}
        def raises : Prop := #{claims.join(" ∧\n  ")}
        #{'abbrev holds := raises' if writable}
        theorem checked : raises := by
          have fault : sourcePlan.denote closedEnv = none := by rfl
          have run : evalYarv emitted.length emitted closedEnv =
              arithmeticResult (sourcePlan.denote closedEnv) := #{outer ? "by rfl" : "(rawBranchOutcome (fun _ => 0)).2"}
          rw [fault] at run
          exact ⟨#{evidence.join(",")}⟩
        end #{ns}
        def check#{index} : Prop := #{ns}.raises
        theorem case#{index} : check#{index} := #{ns}.checked
      LEAN
    end
  end
end
