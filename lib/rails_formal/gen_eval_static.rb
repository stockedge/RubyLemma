# frozen_string_literal: true
require_relative "gen_eval_handlers"
require_relative "gen_eval_handler_evidence"
require_relative "gen_eval_handler_source"

module RailsFormal
  # A block has its own local table, like an eval frame. This is a
  # conditional translation check, never evidence that Kernel#eval ran.
  class GenEvalStatic < GenEvalScope
    attr_reader :equation

    def self.analyze(scan,runtime,dir)
      observed = Hash.new { |h,k| h[k] = [] }
      Array(runtime&.fetch("events")).each do |event|
        caller = event["caller"]
        next unless caller && caller["method"] == "eval"
        key = caller.values_at("path","sha256","line","node_id") + [event["sha256"]]
        observed[key] << event["eval_scope"]
      end
      cache = {}
      scan.eval_scopes.flat_map do |key,(outer,choices,explicit,_,seq)|
        choices.map do |sha,text|
          row = {"path"=>key[0],"source_sha256"=>key[1],"line"=>key[2],"node_id"=>key[3],
            "candidate_sha256"=>sha,"scope"=>"synthetic_integer_block","status"=>"unknown",
            "model_status"=>"unknown","instruction_comparison"=>"unobserved"}
          seen = observed[key + [sha]]
          compiler = new
          handlers = source = nil
          result = catch(:invalid_scope) do
            if String === explicit
              {"reason"=>"external_binding"}
            else
              if !explicit && seq && !seq[12].empty?
                handlers = GenEvalHandlers.extract(seq,key.last,text)
                source = GenEvalHandlerSource.read(scan.eval_handler_sources[key],key.last,text) if handlers
                row["caller_handlers"] = handlers || {"status"=>"unknown"}
              end
              compiler.compile_candidate(outer,text,explicit,dir,cache,handlers:handlers,caller_seq:seq,handler_source:source)
            end
          end
          row["model_status"] = result.delete("status") || "unknown"
          row.merge!(result)
          if handlers
            handlers["source_status"] = (source && !handlers["reason"] && row.dig("outcome_certificate","status")) || "unknown"
          end
          yield key,sha,compiler.equation if block_given? && row["model_status"] == "proved"
          %w[instruction raw_instruction].each do |kind|
            field = "#{kind}_sha256"
            digests = seen.map { |scope| scope && scope[field] }
            row["#{kind}_comparison"] = if seen.empty?
                                          "unobserved"
                                        elsif !row[field] || digests.any?(&:nil?)
                                          "unavailable"
                                        elsif digests.all?(row[field])
                                          "matched"
                                        else
                                          "different"
                                        end
          end
          row
        end
      end
    end

    def compile_candidate(outer,text,explicit,dir,cache,handlers:nil,caller_seq:nil,handler_source:nil)
      @handler_source = handler_source
      @handlers = explicit ? nil : handlers
      @handler_evidence = GenEvalHandlerEvidence.declarations(caller_seq,text) if @handlers
      reject("candidate_limit") if text.bytesize > 16384
      names = outer.flatten.uniq
      reject("unsupported_layout") unless names.all? { |n| n.to_s.match?(/\A[a-z_][a-zA-Z0-9_]*\z/) }
      parsed = Prism.parse(text,scopes:outer.reverse + [[]])
      reject unless parsed.success? && parsed.value.locals.size + names.size <= 64
      reads = {}
      pending = [parsed.value]
      512.times do
        node = pending.pop
        break unless node
        case node
        when Prism::LocalVariableReadNode, Prism::LocalVariableOperatorWriteNode
          reads[node.name] = true if node.depth.positive?
        end
        pending.concat(node.compact_child_nodes)
      end
      reject("candidate_limit") unless pending.empty?
      # A terminal eval method has no preceding statements. Non-parameter
      # locals begin uninitialized, even if the payload reads them after a store.
      if @handler_source && @handlers
        parameters = @handler_source.fetch(4)
        reads.select! { |name,_| parameters.include?(name) }
      end
      payload = {"inner"=>self.class.layout(parsed.value.locals),"explicit"=>explicit,
                 "integer"=>names.map { |name| reads.key?(name) }}
      # Check the source grammar before interpolating it into a compile-only wrapper.
      prepare(outer,text,payload)
      @lets = []
      @budget = 256
      parsed.value.statements.body.each { |stmt| expr(stmt) }
      source = "proc {\n#{text}\n}"
      outer.each do |table|
        params = table.empty? ? "" : "|; #{table.join(',')}|"
        source = "proc { #{params}\n#{source}\n}"
      end
      seq = RubyVM::InstructionSequence.compile(source)
      (outer.reverse + [parsed.value.locals]).each do |table|
        children = []
        seq.each_child { |child| children << child }
        reject("unexpected_children") unless children.one?
        seq = children.first
        body = seq.to_a
        reject("frame_mismatch") unless body[9] == :block && body[10] == table && body[12].empty?
      end
      body = seq.to_a
      reject("unsupported_instructions") if body[13].size > 256
      payload["code"] = self.class.normalize(body) || reject("unsupported_instructions")
      @raw_body = GenEvalHandlerEvidence.eval_body(body) || reject("unsupported_raw_body")
      @faults = []
      outcome = nil
      result = validate(outer,text,payload,dir,cache,prefix:"eval_candidate",raw_body:@raw_body) do |run,expected,code,initial,value|
        variables = {}
        outer.each_with_index do |table,d|
          table.each_with_index do |name,i|
            variables[name.to_s] ||= "x#{d}_#{i}" if reads[name]
          end
        end
        @equation = [variables,run,expected]
        outcome = [code,initial,value] if @handlers || !@faults.empty?
      end
      if outcome
        inputs = @equation.first.values
        if @handlers
          extra = handler_inputs(caller_seq,payload.fetch("code"))
          if extra
            flags = names.map { |name| reads.key?(name) || extra.include?(name) }
            @handlers["integer_inputs"] = names.zip(flags).filter_map { |name,flag| name.to_s if flag }
            # Rebuild the exceptional paths without changing the body-only equation.
            if flags != payload["integer"]
              prepare(outer,text,payload.merge("integer"=>flags))
              inputs = @slots.flatten.compact
              initial = frames
              @lets,@faults,@budget = [],[],256
              value,code = translate(parsed,payload)
              outcome = [code,initial,value]
            end
          else
            @handlers["reason"] ||= "uninitialized_handler_slot"
            @handlers = nil
          end
        end
        result["outcome_certificate"] = outcome_certificate(*outcome,dir,cache,explicit,inputs)
      end
      result.merge("integer_inputs"=>names.select { |n| reads[n] }.map(&:to_s),
                   "instruction_sha256"=>self.class.instruction_digest(payload),
                   "raw_instruction_sha256"=>Digest::SHA256.hexdigest(@raw_body))
    rescue SyntaxError,ArgumentError,EncodingError,IndexError,KeyError,SystemStackError
      reject("unsupported_candidate")
    end

    private

    # nil denotes an unreachable path here. Missing slots are unknown.
    def merge_values(previous,current)
      return current.dup unless previous
      previous.each_with_object({}) do |(key,value),out|
        other = current[key]
        next unless value && other
        if value == other
          out[key] = value
        elsif value != 0 && other != 0
          out[key] = :nonzero
        end
      end
    end

    def caller_values(values)
      values.each_with_object({}) do |((depth,slot),value),out|
        out[[depth-1,slot]] = value if depth.positive? && value
      end
    end

    def reachable_ops(code,locals={})
      stack = []
      code.each do |op,slot,depth|
        division = %w[floorDiv floorMod].include?(op)
        divisor = stack.last
        yield op,slot,depth,division && (divisor.nil? || divisor == 0)
        return false if division && divisor == 0
        depth ||= op.start_with?("outer") ? 1 : 0
        case op
        when "push" then stack << slot
        when "read","inner_read","outer_read" then stack << locals[[depth,slot]]
        when "write","inner_write","outer_write" then locals[[depth,slot]] = stack.pop
        when "dup" then stack << stack.fetch(-1)
        when "pop" then stack.pop
        when "leave" then break
        when *UNARY.values
          x = stack.pop
          stack << if x.is_a?(Integer)
                     bounded_constant(x.public_send(UNARY.key(op)))
                   elsif x == :nonzero && %w[positive negate absolute magnitude].include?(op)
                     :nonzero
                   end
        when *OPS.values.map(&:last)
          x,y = stack.pop(2)
          operator = OPS.values.rassoc(op).first
          stack << if x.is_a?(Integer) && y.is_a?(Integer)
                     bounded_constant(x.public_send(operator,y))
                   elsif op == "mul" && x && y && x != 0 && y != 0
                     :nonzero
                   end
        else reject("unknown_operand")
        end
      end
      true
    end

    def bounded_constant(x)
      x if x && x.abs.bit_length <= 1024
    end

    # In straight-line code initialized slots only accumulate. The first
    # possible fault therefore gives the smallest exceptional exit state.
    def handler_inputs(seq,body)
      locals = seq.fetch(10)
      required = seq.fetch(11).fetch(:lead_num,0)
      if @handler_source
        _,_,_,source_locals,parameters = @handler_source
        unless source_locals == locals && required == parameters.size && locals.take(required) == parameters
          @handlers["reason"] = "handler_layout_mismatch"
          return
        end
      end
      inputs = []
      normal = {}
      fault = nil
      values = {}
      recovery_values = nil
      returns = reachable_ops(body,values) do |op,slot,depth,may_fail|
        if may_fail
          fault ||= normal.dup
          recovery_values = merge_values(recovery_values,caller_values(values))
        end
        normal[slot] = true if op == "outer_write" || (op == "write" && depth == 1)
      end
      recovered = (fault || normal).dup
      cleanup_values = returns ? caller_values(values) : nil
      if fault && !@handlers["recovery"]
        cleanup_values = merge_values(cleanup_values,recovery_values)
      end
      interrupted = nil
      @handlers.values_at("recovery","cleanup").each_with_index do |ops,i|
        next unless ops
        next if i.zero? && !fault
        written = if i.zero?
                    recovered
                  elsif !returns
                    (interrupted || recovered).dup
                  elsif fault
                    normal.select { |slot,_| (interrupted || recovered)[slot] }
                  else
                    normal.dup
                  end
        arm_values = i.zero? ? recovery_values : cleanup_values
        completed = reachable_ops(ops,arm_values || {}) do |op,slot,_,may_fail|
          if i.zero? && may_fail
            interrupted ||= written.dup
            cleanup_values = merge_values(cleanup_values,arm_values)
          end
          next unless %w[inner_read inner_write].include?(op)
          index = locals.size + 2 - slot
          return unless index.between?(0,locals.size-1)
          if op == "inner_write"
            written[slot] = true
          elsif !written[slot]
            return unless index < required
            inputs << locals.fetch(index)
          end
        end
        cleanup_values = merge_values(cleanup_values,arm_values) if i.zero? && completed
      end
      inputs.uniq
    end

    def outcome_certificate(code,initial,value,dir,cache,explicit,inputs)
      params = inputs.map { |v| "(#{v} : Int)" }.join(" ")
      args = inputs.join(" ")
      proof,expected = outcome_model(@raw_body,code,initial,value,params,args)
      unless explicit
        proof << <<~LEAN
          theorem evalHandled #{params} (recovery cleanup : Option (List EvalScope.Op)) :
              EvalScope.handle (evalBody #{args}) recovery cleanup =
              EvalScope.handle #{expected} recovery cleanup := by
            rw [evalOutcome #{args}]
        LEAN
        if @handlers
          recovery,cleanup = @handlers.values_at("recovery","cleanup").map do |ops|
            ops ? "(some [#{ops.map { |op| instruction(*op) }.join(',')}])" : "none"
          end
          proof << @handler_evidence
          if @handler_source
            slots,src_rescue,src_ensure = @handler_source
            proof << <<~LEAN
              def sourceRecovery : Option (List EvalScope.ArmExpr) := #{src_rescue}
              def sourceCleanup : Option (List EvalScope.ArmExpr) := #{src_ensure}
              def sourceExpressions := sourceRecovery.getD [] ++ sourceCleanup.getD []
              theorem sourceExpressionsValid :
                  sourceExpressions.all (EvalScope.ArmExpr.valid #{slots}) = true := by rfl
              theorem sourceExpressionAgreement (e : EvalScope.ArmExpr) (mem : e ∈ sourceExpressions)
                  (f : EvalScope.LocalFrame #{slots}) (tail : List EvalScope.Frame)
                  (s : List Int) (code : List EvalScope.Op) :
                  EvalScope.runOutcome (EvalScope.lowerExpr #{slots} e ++ code) (f.val :: tail) s =
                    EvalScope.sourceExpr tail e f (fun v g =>
                      EvalScope.runOutcome code (g.val :: tail) (v :: s)) :=
                EvalScope.lowerExprCorrect e (List.all_eq_true.mp sourceExpressionsValid e mem) f tail s code
              def loweredRecovery := sourceRecovery.map (EvalScope.lowerRecovery #{slots})
              def loweredCleanup := sourceCleanup.map (EvalScope.lowerCleanup #{slots})
              theorem sourceHandlers : decodedCaller = some (loweredRecovery,loweredCleanup,loweredCleanup) := by rfl
              theorem decodedArmAgreement (f : EvalScope.LocalFrame #{slots}) (tail : List EvalScope.Frame) :
                  decodedCaller.map (fun a =>
                    (EvalScope.runArm (f.val :: tail) a.1, EvalScope.runArm (f.val :: tail) a.2.1,
                     EvalScope.runArm (f.val :: tail) a.2.2)) =
                  some (sourceRecovery.map (fun b => EvalScope.evalRecovery tail b f),
                        sourceCleanup.map (fun b => EvalScope.evalCleanup tail b f),
                        sourceCleanup.map (fun b => EvalScope.evalCleanup tail b f)) :=
                EvalScope.decodedArmsCorrect sourceRecovery sourceCleanup sourceExpressionsValid
                  decodedCaller sourceHandlers f tail
            LEAN
          end
          arms = @handler_source ? "loweredRecovery loweredCleanup" : "#{recovery} #{cleanup}"
          proof << <<~LEAN
            theorem decodedHandlers : decodedCaller = some (#{recovery},#{cleanup},#{cleanup}) := by rfl
            theorem handlerReadsInitialized #{params} :
                EvalScope.handlerReads [#{code}] #{initial} #{recovery} #{cleanup} = true := by rfl
            def callerOutcome #{params} := decodedCaller.bind fun arms =>
              EvalScope.handle (evalBody #{args}) arms.1 arms.2.1
            theorem callerAgreement #{params} :
                callerOutcome #{args} = EvalScope.handle #{expected} #{arms} := by
              unfold callerOutcome
              rw [#{@handler_source ? "sourceHandlers" : "decodedHandlers"}]
              exact evalHandled #{args} _ _
          LEAN
          if @handler_source
            proof << <<~LEAN
              theorem sourceCallerAgreement #{params} :
                  callerOutcome #{args} = EvalScope.sourceHandle #{expected} sourceRecovery sourceCleanup := by
                rw [callerAgreement #{args}]
                apply EvalScope.handleCorrect (n := #{slots}) _ _ _ _ sourceExpressionsValid
                repeat' first | rfl | split
            LEAN
          end
        end
      end
      verify_outcome(proof,dir,cache,"eval_outcome")
    end

  end
end
