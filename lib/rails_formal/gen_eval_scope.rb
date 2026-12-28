# frozen_string_literal: true
require "digest"
require "prism"
require_relative "gen_eval_handler_evidence"

module RailsFormal
  # Translation validation for observed, Kernel#eval integer frames.
  class GenEvalScope
    MODEL = File.read(File.join(__dir__,"eval_scope.lean")).freeze
    LOCAL_NAMES = Binding.instance_method(:local_variables)
    LOCAL_VALUE = Binding.instance_method(:local_variable_get)
    OPS = {opt_plus: [:+,"add"],opt_minus: [:-,"sub"],opt_mult: [:*,"mul"],
           opt_and: [:&,"bitAnd"],opt_or: [:|,"bitOr"],opt_send_without_block: [:^,"bitXor"],
           opt_div: [:/,"floorDiv"],opt_mod: [:%,"floorMod"]}.freeze
    UNARY = {succ:"successor",next:"nextInt",pred:"predecessor",:+@ =>"positive",
             abs:"absolute",magnitude:"magnitude",
             :-@ =>"negate",:~ =>"complement"}.freeze
    SIMPLE = {dup: "dup",pop: "pop",leave: "leave"}.freeze
    ACCESS = {getlocal_WC_0: "inner_read",getlocal_WC_1: "outer_read",
              setlocal_WC_0: "inner_write",setlocal_WC_1: "outer_write"}.freeze

    def self.layout(names)
      Digest::SHA256.hexdigest(Marshal.dump(names))
    end

    def self.capture(tp,seq,context)
      binding,explicit,origin = context
      return {"untracked"=>true} if origin == :untracked
      receiver = tp.defined_class.equal?(Binding)
      return unless tp.method_id == :eval && (receiver || tp.defined_class.equal?(Kernel))
      return if receiver && !(origin && BasicObject.instance_method(:equal?).bind_call(tp.self,binding))
      body = seq.to_a
      return unless body[9] == :eval && body[12].empty? && body[13].size <= 256
      return unless binding
      return if LOCAL_NAMES.source_location || LOCAL_VALUE.source_location
      outer = LOCAL_NAMES.bind_call(binding)
      return if outer.size + body[10].size > 64
      code = normalize(body)
      return unless code
      raw = GenEvalHandlerEvidence.raw_instructions(body)
      return unless raw
      {"outer"=>layout(outer),"receiver"=>receiver,"binding_origin"=>origin,"explicit"=>explicit,"inner_size"=>body[10].size,"inner"=>layout(body[10]),"code"=>code,
       "raw_instructions"=>raw,
       "integer"=>outer.map { |name| Integer === LOCAL_VALUE.bind_call(binding,name) }}
    rescue StandardError
      nil
    end

    def self.normalize(body)
      body[13].grep(Array).map do |op,arg,*extra|
        if [:getlocal,:setlocal].include?(op)
          return unless extra.one?
          next [op == :getlocal ? "read" : "write",arg,extra.first]
        end
        return unless extra.empty?
        if op == :opt_send_without_block && Hash === arg && %i[div modulo].include?(arg[:mid])
          return unless arg.eql?({mid:arg[:mid],flag:16,orig_argc:1})
          next [arg[:mid] == :div ? "floorDiv" : "floorMod"]
        end
        if (binary = OPS[op]) && arg.eql?({mid:binary.first,flag:16,orig_argc:1})
          next [binary.last]
        end
        case op
        when :putobject_INT2FIX_0_ then ["push",0]
        when :putobject_INT2FIX_1_ then ["push",1]
        when :putobject
          return unless Integer === arg && arg.bit_length <= 1024
          ["push",arg]
        when *ACCESS.keys then [ACCESS.fetch(op),arg]
        when *SIMPLE.keys then [SIMPLE.fetch(op)]
        when :opt_succ,:opt_send_without_block
          return unless Hash === arg && (name = UNARY[arg[:mid]])
          return unless op == (arg[:mid] == :succ ? :opt_succ : :opt_send_without_block)
          return unless arg.eql?({mid:arg[:mid],flag:16,orig_argc:0})
          [name]
        else return
        end
      end
    end

    def self.instruction_digest(payload)
      Digest::SHA256.hexdigest(JSON.generate(payload.values_at("inner","code")))
    end

    def self.bind(scan,doc,dir)
      cache = {}
      groups = Hash.new { |h,k| h[k] = [] }
      retained = Hash.new { |h,k| h[k] = [] }
      clean = doc.values_at("exit_code","errors","truncated") == [0,0,false]
      doc.fetch("events").each do |event|
        payload = event.delete("scope_input")
        if (id = event.delete("incomplete_binding") || payload&.dig("binding_origin","instance"))
          groups[id] << (step = [payload || {}])
        else
          step = nil
        end
        caller = event["caller"]
        next unless caller && caller["method"] == "eval"
        result = event["eval_scope"] = {"scope"=>"integer_eval_frames","status"=>"unknown"}
        result["reason"] = "incomplete_runtime"
        next unless clean
        result["reason"] = "unsupported_context"
        key = caller.values_at("path","sha256","line","node_id")
        context = scan.eval_scopes[key]
        next unless context
        outer,choices,explicit,receiver,seq = context
        if String === explicit
          next unless payload
          result["reason"] = "untracked_binding"
          origin = payload["binding_origin"]
          next unless origin
          key = origin["key"]
          producer = scan.binding_origins[key]
          next unless producer && origin["digest"] && GenGuardRuntime.digest(producer.last) == origin["digest"]
          result["binding_mode"] = receiver ? "receiver" : "argument"
          outer = retained.fetch(id,[]) + producer.first
          explicit = true
          result["binding_origin"] = {"path"=>key[0],"line"=>key[2],"node_id"=>key[3],
            "instance"=>origin["instance"],"returned"=>origin["returned"]}
        end
        text = choices[event["sha256"]]
        result["reason"] = "unmatched_payload"
        next unless text
        result["reason"] = "unsupported_instructions"
        next unless payload
        result["reason"] = "frame_mismatch"
        next unless receiver == payload["receiver"]
        next unless layout(outer.flatten.uniq) == payload["outer"] && explicit == payload["explicit"]
        digest = GenGuardRuntime.digest(seq)
        next unless digest && digest == event.dig("guard_frame","iseq_sha256")
        result["instruction_sha256"] = instruction_digest(payload)
        result.merge!(payload.slice("exception_comparison","fault_operation"))
        comparison = result["runtime_comparison"] = payload.fetch("comparison","unavailable")
        checked = catch(:invalid_scope) do
          raw = GenEvalHandlerEvidence.render_body(payload["raw_instructions"])
          throw :invalid_scope,{"reason"=>"invalid_raw_body"} unless raw
          result["raw_instruction_sha256"] = Digest::SHA256.hexdigest(raw)
          new.validate(outer,text,payload,dir,cache,raw_body:raw,observed:result) do
            throw :invalid_scope,{"reason"=>comparison} unless comparison == "matched" && payload["completed"]
          end
        end
        result.delete("reason")
        result.merge!(checked)
        if step
          result["binding_continuous"] = payload["continuous"] == true
          normal = result["status"] == "proved"
          matched = payload["exception_comparison"] == "matched" ||
                    (comparison == "matched" && payload["completed"])
          next unless normal || (matched && result.dig("outcome_certificate","status") == "proved")
          step.push(outer,text,normal)
          added = result.fetch("inner_locals")
          retained[id].unshift(added.map(&:to_sym)) unless added.empty?
        end
      end
      chains = groups.filter_map do |id,steps|
        next if steps.size < 2
        checked = if steps.any? { |step| step[3] == false }
                    cert = catch(:invalid_scope) { new.outcome_chain(steps,dir,id) }
                    {"reason"=>"conditional_outcomes","outcome_certificate"=>{"status"=>"unknown"}.merge(cert)}
                  else
                    catch(:invalid_scope) { new.chain(steps,dir,id) }
                  end
        {"instance"=>id,"steps"=>steps.size,"scope"=>"integer_eval_chain","status"=>"unknown"}.merge(checked)
      end
      doc["eval_chains"] = chains unless chains.empty?
    end

    def chain(steps,dir,id)
      reject("chain_limit") unless steps.size.between?(1,16)
      @lets = []
      @budget = 256
      outputs = []
      observed = []
      params = args = initial = carried = nil
      expected_outer = steps.first[1]
      offset = 1
      programs = steps.each_with_index.map do |(payload,outer,text),i|
        reject("incomplete_chain") unless text && payload["completed"] && payload.dig("binding_origin","ordinal") == i+1
        reject("state_gap") unless payload["continuous"]
        reject("binding_mismatch") unless payload.dig("binding_origin","instance") == id
        raw = GenEvalHandlerEvidence.render_body(payload["raw_instructions"])
        reject("invalid_raw_body") unless raw && payload["comparison"] == "matched"
        reject("frame_mismatch") unless outer == expected_outer
        parsed = prepare(outer,text,payload)
        if carried
          reject("frame_mismatch") unless carried.map { |row| row.map(&:nil?) } == @slots.drop(1).map { |row| row.map(&:nil?) }
          @slots = [@slots.first] + carried
        else
          params = parameters
          args = @slots.flatten.compact.join(" ")
          initial = frames(1)
        end
        result,code = translate(parsed,payload)
        outputs << result
        offset = @slots.first.empty? ? 1 : 0
        carried = @slots.drop(offset)
        expected_outer = @tables.drop(offset)
        reject("frame_mismatch") unless payload["inner_size"] == @slots.first.size
        observed << "(#{@slots.first.size},#{raw})"
        "(#{@slots.first.size},[#{code}])"
      end
      proof = MODEL + <<~LEAN

        def observedChain : List EvalScope.RawStep := [#{observed.join(',')}]
        def expectedPrograms : List EvalScope.Program := [#{programs.join(',')}]
        theorem decodedChainAgreement #{params} :
            EvalScope.runRawChain observedChain #{initial} =
              (#{@lets.join}some (expectedPrograms,[#{outputs.join(',')}],#{frames(offset)})) := by rfl
        theorem evalChain #{params} :
            EvalScope.chain expectedPrograms #{initial} =
              (#{@lets.join}some ([#{outputs.join(',')}],#{frames(offset)})) :=
          EvalScope.rawChainCorrect observedChain #{initial} expectedPrograms _ _ (decodedChainAgreement #{args})
      LEAN
      reject("chain_limit") if proof.bytesize > 131072
      GenAudit.verify(dir,"eval_chain_#{id}.lean",proof)
    rescue ArgumentError,KeyError,IndexError,SystemStackError
      reject
    end

    def outcome_chain(steps,dir,id)
      reject("chain_limit") unless steps.size.between?(2,16)
      @budget = 512
      @steps = steps
      @literal_steps = {}
      summaries = {}
      expected_outer = steps.first[1]
      declarations = steps.each_with_index.map do |(payload,outer,text),i|
        matched = payload["exception_comparison"] == "matched" ||
                  (payload["comparison"] == "matched" && payload["completed"])
        reject("incomplete_chain") unless text && matched && payload.dig("binding_origin","ordinal") == i+1
        reject("binding_mismatch") unless payload.dig("binding_origin","instance") == id
        reject("state_gap") unless payload["continuous"]
        reject("frame_mismatch") unless outer == expected_outer
        raw = GenEvalHandlerEvidence.render_body(payload["raw_instructions"]) || reject("invalid_raw_body")
        parsed = prepare(outer,text,payload)
        reject("frame_mismatch") unless payload["inner_size"] == @slots.first.size
        expected_outer = @tables.first.empty? ? outer : @tables
        declaration = "def step#{i} : EvalScope.RawStep := (#{@slots.first.size},#{raw})"
        key = [raw,text,@tables,@slots]
        if summaries.key?(key)
          @literal_steps[i] = summaries.fetch(key)
        elsif (lemma = literal_step(i,parsed,payload))
          @literal_steps[i] = summaries[key] = i
          declaration << "\n" << lemma
        end
        declaration
      end
      payload,outer,text = steps.first
      prepare(outer,text,payload)
      params = parameters
      args = @slots.flatten.compact.join(" ")
      initial = frames(1)
      @snapshots = true
      @paths = 0
      expected,tactics = trace_branch(0,@slots.drop(1),[],[])
      proof = MODEL + "\n" + declarations.join("\n") + <<~LEAN

        def observedOutcomes #{params} := EvalScope.runResumed #{trace_steps(0)} #{initial} []
        theorem resumedAgreement #{params} :
            observedOutcomes #{args} = #{expected} := by
          unfold observedOutcomes
          #{tactics.join("\n").gsub("\n","\n  ")}
      LEAN
      reject("chain_limit") if proof.bytesize > 131072
      GenAudit.verify(dir,"eval_resumed_#{id}.lean",proof)
    rescue ArgumentError,KeyError,IndexError,SystemStackError
      reject
    end

    # Summarize any deterministic straight-line outcome with no symbolic divisor.
    def literal_step(i,parsed,payload)
      params,initial,outer = parameters,frames,frames(1)
      @slots = @slots.map(&:dup)
      @lets,@faults,@snapshots = [],[],true
      budget = @budget
      value,code = translate(parsed,payload)
      @budget = budget
      # Symbolic divisors remain for trace_branch to split independently.
      fault = @faults.find { |entry| entry.last.nil? || entry.last.zero? }
      return if fault && fault.last.nil?

      if fault && fault.last == 0
        index,_,_,@slots = fault
        lets = @lets.take(index)
        outcome = ".zeroDivisionError"
      else
        lets = @lets
        outcome = ".returned #{value}"
      end
      after = frames(@slots.first.empty? ? 1 : 0)
      sizes = @tables.map(&:size).inspect
      <<~LEAN
        theorem resumeStep#{i} #{params} (rest : List EvalScope.RawStep) (done : List EvalScope.Outcome) :
            EvalScope.runResumed (step#{i} :: rest) #{outer} done =
            (#{lets.join}EvalScope.runResumed rest #{after} (#{outcome} :: done)) := by
          have dec : EvalScope.decodeBody #{sizes} step#{i}.2 = some [#{code}] := by rfl
          change EvalScope.resumeAfter ((EvalScope.decodeBody #{sizes} step#{i}.2).bind fun ops =>
            EvalScope.runOutcome ops #{initial} []) (fun out fs => EvalScope.runResumed rest fs (out :: done)) = _
          rw [dec]
          simp [EvalScope.runOutcome, EvalScope.slot, EvalScope.resumeAfter, EvalScope.bindingExit, EvalScope.bindingFrames]
      LEAN
    end
    def trace_steps(start)
      "[" + (start...@steps.size).map { |i| "step#{i}" }.join(",") + "]"
    end

    # Generate both continuations at every possible symbolic fault.
    # Budget exhaustion rejects the entire certificate.
    def trace_branch(i,carried,lets,done,zero={})
      reject("chain_limit") if (@paths += 1) > 64
      if i == @steps.size
        @slots = carried
        return ["(#{lets.join}some ([#{done.join(',')}],#{frames}))",["rfl"]]
      end
      payload,outer,text = @steps[i]
      parsed = prepare(outer,text,payload)
      compatible = @slots.drop(1).map { |frame| frame.map(&:nil?) } == carried.map { |frame| frame.map(&:nil?) }
      @slots = [@slots.first] + carried
      @lets,@faults = lets.dup,[]
      value,_ = translate(parsed,payload)
      completed,final,faults = @lets,@slots,@faults
      actual = outcome_expression(value)
      rest = trace_steps(i+1)
      prior = "[#{done.reverse.join(',')}]"
      tactics = ["change EvalScope.resumeAfter #{actual} (fun out fs => EvalScope.runResumed #{rest} fs (out :: (#{lets.join}#{prior}))) = _"]
      offset = final.first.empty? ? 1 : 0
      if compatible && (first = @literal_steps[i])
        tactics = []
        tactics << "try simp only [EvalScope.resumeAfter, EvalScope.bindingExit, EvalScope.bindingFrames, List.isEmpty, ite_true, ite_false, Bool.false_eq_true, not_false_eq_true, eq_self]"
        tactics << "rw [show step#{i} = step#{first} from rfl]" unless first == i
        tactics << "rw [resumeStep#{first}]"
      end
      # Expressions contain immutable parameter or let names. A new write
      # gets a fresh name. Never share these facts across sibling paths.
      conditions = []
      split_here = {}
      faults.each do |index,divisor,_,snapshot,literal|
        unless literal.nil?
          next unless literal.zero?
          branch,sub = trace_branch(i+1,snapshot.drop(offset),completed.take(index),done+[".zeroDivisionError"],zero)
          return ["(#{conditions.join}#{branch})",tactics+sub]
        end
        # Lean's split also rewrites identical tests in this step's suffix.
        next if split_here[divisor]
        split_here[divisor] = true
        # Expose tests under let-bound assignments on both sides of the goal.
        tactics << "try dsimp only" << "split"
        if zero[divisor] == false
          tactics << "· contradiction"
          next
        end
        prefix = completed.take(index)
        branch,sub = trace_branch(i+1,snapshot.drop(offset),prefix,done+[".zeroDivisionError"],zero.merge(divisor=>true))
        tactics << "· #{sub.join("\n").gsub("\n","\n  ")}"
        if zero[divisor]
          return ["(#{conditions.join}#{branch})",tactics+["contradiction"]]
        end
        zero = zero.merge(divisor=>false)
        conditions << "if (#{prefix.join}#{divisor}) == 0 then #{branch} else "
      end
      normal,sub = trace_branch(i+1,final.drop(offset),completed,done+[".returned #{value}"],zero)
      ["(#{conditions.join}#{normal})",tactics+sub]
    end

    def parameters
      @slots.flatten.compact.map { |v| "(#{v} : Int)" }.join(" ")
    end

    def prepare(outer,text,payload)
      outer = [outer] if outer.empty? || Symbol === outer.first
      parsed = Prism.parse(text,scopes:outer.reverse + [[]])
      reject unless parsed.success?
      inner = parsed.value.locals
      reject("frame_mismatch") unless self.class.layout(inner) == payload["inner"]
      flags = payload.fetch("integer")
      visible = outer.flatten.uniq
      reject unless flags.size == visible.size && flags.all? { |v| true.equal?(v) || false.equal?(v) }
      @tables = [inner] + outer
      types = visible.zip(flags).to_h
      @slots = [Array.new(inner.size)] + outer.each_with_index.map do |names,d|
        names.each_with_index.map { |name,i| "x#{d}_#{i}" if types.delete(name) }
      end
      @depths = {}
      @writes = []
      parsed
    end

    def translate(parsed,payload)
      result = nil
      parsed.value.statements.body.each { |stmt| result = expr(stmt) }
      reject unless result
      code = payload.fetch("code").map { |op| instruction(*op) }.join(",")
      [result,code]
    end

    def validate(outer,text,payload,dir,cache,prefix: "eval_scope",raw_body:nil,observed:nil)
      parsed = prepare(outer,text,payload)
      inner = @tables.first
      params = parameters
      args = @slots.flatten.compact.join(" ")
      initial = frames
      @faults = [] if observed
      @lets = []
      @budget = 256
      result,code = translate(parsed,payload)
      run = "EvalScope.run [#{code}] #{initial} []"
      expected = "(#{@lets.join}some (#{result},#{frames}))"
      if observed && raw_body && !@faults.empty?
        # This is a theorem about the recorded program, not a runtime match.
        outcome,exit_state = outcome_model(raw_body,code,initial,result,params,args)
        if payload["binding_origin"]
          observed["inner_locals"] = inner.map(&:to_s)
          outcome << <<~LEAN
            def bindingOutcome #{params} := EvalScope.bindingExit
              (decodedEvalBody.bind fun ops => EvalScope.runOutcome ops #{initial} [])
            theorem bindingOutcomeAgreement #{params} :
                bindingOutcome #{args} = EvalScope.bindingExit #{exit_state} := by
              unfold bindingOutcome
              rw [decodedEvalAgreement #{args}]
          LEAN
        end
        observed["outcome_certificate"] = verify_outcome(outcome,dir,cache,"observed_outcome")
      end
      yield run,expected,code,initial,result if block_given?
      proof = MODEL + "\ntheorem evalScope #{params} :\n  #{run} =\n" \
        "  #{expected} := by rfl\n"
      proof << body_evidence(raw_body,code,initial,params,expected,"run") if raw_body
      reject if proof.bytesize > 131072
      digest = Digest::SHA256.hexdigest(proof)
      cache[digest] ||= GenAudit.verify(dir,"#{prefix}_#{cache.size}.lean",proof)
      cache[digest].merge("outer_writes"=>@writes.uniq,"inner_locals"=>inner.map(&:to_s),
        "explicit_binding"=>payload["explicit"],"write_depths"=>@depths)
    rescue ArgumentError,KeyError,IndexError,SystemStackError
      reject
    end

    private

    def outcome_expression(value)
      parts = @lets + ["some (.returned #{value},#{frames})"]
      @faults.reverse_each do |i,divisor,state,_,literal|
        if literal.nil?
          parts.insert(i,"if #{divisor} == 0 then some (.zeroDivisionError,#{state}) else ")
        elsif literal.zero?
          parts = parts.take(i) << "some (.zeroDivisionError,#{state})"
        end
      end
      "(#{parts.join})"
    end

    def outcome_model(raw,code,initial,value,params,args)
      expected = outcome_expression(value)
      proof = MODEL + body_evidence(raw,code,initial,params,expected,"runOutcome") + <<~LEAN

        def evalBody #{params} := decodedEvalBody.bind fun ops => EvalScope.runOutcome ops #{initial} []
        theorem evalOutcome #{params} :
            evalBody #{args} = #{expected} := decodedEvalAgreement #{args}
      LEAN
      [proof,expected]
    end

    def verify_outcome(proof,dir,cache,prefix)
      return {"status"=>"unknown","reason"=>"outcome_limit"} if proof.bytesize > 131072
      cache[Digest::SHA256.hexdigest(proof)] ||= GenAudit.verify(dir,"#{prefix}_#{cache.size}.lean",proof)
    end

    def body_evidence(raw,code,initial,params,expected,runner)
      <<~LEAN
        def rawEvalBody : List EvalScope.Raw := #{raw}
        def decodedEvalBody := EvalScope.decodeBody #{@tables.map(&:size).inspect} rawEvalBody
        theorem decodedEvalInstructions : decodedEvalBody = some [#{code}] := by rfl
        theorem decodedEvalAgreement #{params} :
            (decodedEvalBody.bind fun ops => EvalScope.#{runner} ops #{initial} []) =
              #{expected} := by
          rw [decodedEvalInstructions]
          #{runner == "runOutcome" && @faults.find { |f| f.last.nil? || f.last.zero? }&.last == 0 ? "simp [EvalScope.runOutcome, EvalScope.slot]" : "rfl"}
      LEAN
    end

    def reject(reason="unsupported_expression")
      throw :invalid_scope,{"reason"=>reason}
    end

    def frames(start=0)
      "[" + @slots.each_index.drop(start).map { |i| frame(i) }.join(",") + "]"
    end

    def frame(depth)
      "[" + @slots.fetch(depth).map { |v| v ? "some #{v}" : "none" }.join(",") + "]"
    end

    def binary_expr(left,op,right)
      case op
      when :&, :|, :^
        name = { :& => "bitAnd", :| => "bitOr", :^ => "bitXor" }.fetch(op)
        "(EvalScope.#{name} #{left} #{expr(right)})"
      when :+, :-, :* then "(#{left} #{op} #{expr(right)})"
      when :/, :%, :div, :modulo
        divisor = expr(right)
        # Capture after both operands, before the assignment consuming this result.
        literal = right.value if Prism::IntegerNode === right
        @faults << [@lets.size,divisor,frames,(@slots.map(&:dup) if @snapshots),literal] if @faults
        # EvalScope.run checks nonzero independently. A symbolic divisor
        # must reduce to a nonzero value for the unconditional proof to close.
        "(Int.#{%i[/ div].include?(op) ? 'fdiv' : 'fmod'} #{left} #{divisor})"
      else reject
      end
    end

    def expr(node)
      reject if (@budget -= 1) < 0
      case node
      when Prism::IntegerNode
        reject if node.value.bit_length > 1024
        "(#{node.value} : Int)"
      when Prism::LocalVariableReadNode,Prism::LocalVariableWriteNode,Prism::LocalVariableOperatorWriteNode
        pos = @tables.fetch(node.depth).index(node.name)
        reject unless pos
        slots = @slots.fetch(node.depth)
        unless Prism::LocalVariableReadNode === node
          if Prism::LocalVariableOperatorWriteNode === node
            old = slots[pos] || reject("input_type")
            value = binary_expr(old,node.binary_operator,node.value)
          else
            value = expr(node.value)
          end
          var = "#{@snapshots ? '_w' : 'w'}#{@lets.size}"
          @lets << "let #{var} : Int := #{value}; "
          @writes << node.name.to_s if node.depth.positive?
          @depths[node.name.to_s] = node.depth
          slots[pos] = var
        else
          slots[pos] || reject("input_type")
        end
      when Prism::ParenthesesNode
        reject unless Prism::StatementsNode === node.body && node.body.body.one?
        expr(node.body.body.first)
      when Prism::CallNode
        if UNARY.key?(node.name) && node.receiver && !node.arguments && !node.block && !node.safe_navigation?
          x = expr(node.receiver)
          return case node.name
                 when :abs,:magnitude then "(Int.ofNat (Int.natAbs #{x}))"
                 when :succ,:next then "(#{x} + 1)"
                 when :pred then "(#{x} - 1)"
                 when :+@ then x
                 when :-@ then "(-#{x})"
                 when :~ then "(-#{x} - 1)"
                 end
        end
        reject if node.block || node.safe_navigation? || !node.receiver
        reject unless node.arguments&.arguments&.one?
        binary_expr(expr(node.receiver),node.name,node.arguments.arguments.first)
      else reject
      end
    end

    def instruction(op,n=nil,depth=nil)
      case op
      when "push"
        reject unless Integer === n && n.bit_length <= 1024
        ".push (#{n})"
      when "read","write",*ACCESS.values
        reject unless Integer === n && n.between?(3,66)
        depth = op.start_with?("outer") ? 1 : 0 if ACCESS.value?(op)
        reject unless Integer === depth && depth.between?(0,@slots.size-1)
        ".#{op.end_with?('read') ? 'get' : 'put'} #{depth} #{n}"
      when *UNARY.values
        reject unless n.nil? && depth.nil?
        ".#{op}"
      when "dup","pop","leave",*OPS.values.map(&:last) then ".#{op}"
      else reject
      end
    end
  end
end
