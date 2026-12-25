# frozen_string_literal: true
require "digest"
require "prism"

module RailsFormal
  # Translation validation for observed, Kernel#eval integer frames.
  class GenEvalScope
    MODEL = File.read(File.join(__dir__,"eval_scope.lean")).freeze
    LOCAL_NAMES = Binding.instance_method(:local_variables)
    LOCAL_VALUE = Binding.instance_method(:local_variable_get)
    OPS = {opt_plus: [:+,"add"],opt_minus: [:-,"sub"],opt_mult: [:*,"mul"]}.freeze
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
      {"outer"=>layout(outer),"receiver"=>receiver,"binding_origin"=>origin,"explicit"=>explicit,"inner_size"=>body[10].size,"inner"=>layout(body[10]),"code"=>code,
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
        case op
        when :putobject_INT2FIX_0_ then ["push",0]
        when :putobject_INT2FIX_1_ then ["push",1]
        when :putobject
          return unless Integer === arg && arg.bit_length <= 1024
          ["push",arg]
        when *ACCESS.keys then [ACCESS.fetch(op),arg]
        when *SIMPLE.keys then [SIMPLE.fetch(op)]
        when *OPS.keys
          mid,name = OPS.fetch(op)
          return unless arg == {mid:mid,flag:16,orig_argc:1}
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
          outer = producer.first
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
        comparison = result["runtime_comparison"] = payload.fetch("comparison","unavailable")
        checked = catch(:invalid_scope) do
          new.validate(outer,text,payload,dir,cache) do
            throw :invalid_scope,{"reason"=>comparison} unless comparison == "matched" && payload["completed"]
          end
        end
        result.delete("reason")
        result.merge!(checked)
        step.push(outer,text) if step && result["status"] == "proved"
      end
      chains = groups.filter_map do |id,steps|
        next if steps.size < 2
        checked = catch(:invalid_scope) { new.chain(steps,dir,id) }
        {"instance"=>id,"steps"=>steps.size,"scope"=>"integer_eval_chain","status"=>"unknown"}.merge(checked)
      end
      doc["eval_chains"] = chains unless chains.empty?
    end

    def chain(steps,dir,id)
      reject("chain_limit") if steps.size > 16
      @lets = []
      @budget = 256
      outputs = []
      params = initial = carried = nil
      programs = steps.each_with_index.map do |(payload,outer,text),i|
        reject("incomplete_chain") unless text && payload["completed"] && payload.dig("binding_origin","ordinal") == i+1
        reject("state_gap") unless payload["continuous"]
        reject("frame_mismatch") unless outer == steps.first[1]
        parsed = prepare(outer,text,payload)
        if carried
          reject("frame_mismatch") unless carried.map { |row| row.map(&:nil?) } == @slots.drop(1).map { |row| row.map(&:nil?) }
          @slots = [@slots.first] + carried
        else
          params = parameters
          initial = frames(1)
        end
        result,code = translate(parsed,payload)
        outputs << result
        carried = @slots.drop(1)
        "(#{@slots.first.size},[#{code}])"
      end
      proof = MODEL + "\ntheorem evalChain #{params} :\n  EvalScope.chain [#{programs.join(',')}] #{initial} =\n" \
        "  (#{@lets.join}some ([#{outputs.join(',')}],#{frames(1)})) := by rfl\n"
      reject("chain_limit") if proof.bytesize > 131072
      GenAudit.verify(dir,"eval_chain_#{id}.lean",proof)
    rescue ArgumentError,KeyError,IndexError,SystemStackError
      reject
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

    def validate(outer,text,payload,dir,cache,prefix: "eval_scope")
      parsed = prepare(outer,text,payload)
      inner = @tables.first
      params = parameters
      initial = frames
      @lets = []
      @budget = 256
      result,code = translate(parsed,payload)
      run = "EvalScope.run [#{code}] #{initial} []"
      expected = "(#{@lets.join}some (#{result},#{frames}))"
      yield run,expected if block_given?
      proof = MODEL + "\ntheorem evalScope #{params} :\n  #{run} =\n" \
        "  #{expected} := by rfl\n"
      reject if proof.bytesize > 131072
      digest = Digest::SHA256.hexdigest(proof)
      cache[digest] ||= GenAudit.verify(dir,"#{prefix}_#{cache.size}.lean",proof)
      cache[digest].merge("outer_writes"=>@writes.uniq,"inner_locals"=>inner.map(&:to_s),
        "explicit_binding"=>payload["explicit"],"write_depths"=>@depths)
    rescue ArgumentError,KeyError,IndexError,SystemStackError
      reject
    end

    private

    def reject(reason="unsupported_expression")
      throw :invalid_scope,{"reason"=>reason}
    end

    def frames(start=0)
      "[" + @slots.each_index.drop(start).map { |i| frame(i) }.join(",") + "]"
    end

    def frame(depth)
      "[" + @slots.fetch(depth).map { |v| v ? "some #{v}" : "none" }.join(",") + "]"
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
            reject unless %i[+ - *].include?(node.binary_operator)
            old = slots[pos] || reject("input_type")
            value = "(#{old} #{node.binary_operator} #{expr(node.value)})"
          else
            value = expr(node.value)
          end
          var = "w#{@lets.size}"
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
        reject if node.block || node.safe_navigation? || !%i[+ - *].include?(node.name)
        reject unless node.arguments&.arguments&.one?
        "(#{expr(node.receiver)} #{node.name} #{expr(node.arguments.arguments.first)})"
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
      when "dup","pop","leave","add","sub","mul" then ".#{op}"
      else reject
      end
    end
  end
end
