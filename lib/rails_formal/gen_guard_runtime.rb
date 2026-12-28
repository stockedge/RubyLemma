# frozen_string_literal: true
require "digest"
require_relative "gen_guard_projection"
require_relative "gen_eval_replay"

module RailsFormal
  # Runtime evidence is separate from static proof status. No source, local
  # values or serialized Ruby objects are returned by this observer.
  class GenGuardRuntime
    # Blocks compiled with a relative path statically may carry absolute paths
    # at load time. Normalize only ISeq operands, never application constants.
    def self.canonical(seq)
      ops = seq[13].map do |insn|
        next insn unless Array === insn && insn.first == :send && Array === insn[2] &&
          insn[2].first == "YARVInstructionSequence/SimpleDataFormat"
        insn.take(2) + [canonical(insn[2])] + insn.drop(3)
      end
      handlers = seq[12].map do |entry|
        kind,child = entry
        next entry unless %i[rescue ensure].include?(kind) && Array === child &&
          child.first == "YARVInstructionSequence/SimpleDataFormat" && child[9] == kind
        [kind,canonical(child)] + entry.drop(2)
      end
      seq.take(6) + seq[8..11] + [handlers,ops] + seq.drop(14)
    end

    def self.digest(seq)
      # File paths differ between compile and require. Bind them separately.
      Digest::SHA256.hexdigest(Marshal.dump(canonical(seq)))
    rescue TypeError,ArgumentError
      nil
    end

    def self.slot_layout(tables)
      visible = tables.flatten.uniq.each_with_index.to_h
      tables.map { |row| row.map { |name| visible.delete(name) } }
    end

    def self.plan(scan)
      result = {}
      scan.units.each do |unit|
        next unless unit["origin"] == "file"
        unit["dynamic"].each do |site|
          model = scan.guard_sources[site.object_id]
          scope = scan.eval_scopes[[unit["path"],unit["sha256"],site["line"],site["node_id"]]]
          seq = model&.sequence || scope&.last
          next unless seq && site["node_id"]
          next unless (sha = digest(seq))
          site["iseq_sha256"] = sha if model
          (result[unit["path"]] ||= []) << [seq[5],seq[4][:code_location],site["node_id"],
            site.fetch("candidate_guards",[]).flatten.flat_map(&:keys).uniq,(slot_layout(scope.first) if scope),
            (scope[2] if scope && String === scope[2]),nil]
        end
      end
      if result.values.flatten(1).any? { |e| e[5] }
        scan.binding_origins.each do |key,(tables,seq)|
          next unless (sha = digest(seq))
          layout = slot_layout(tables)
          (result[key[0]] ||= []) << [seq[5],seq[4][:code_location],key[3],[],false,nil,[key,sha,layout]]
        end
      end
      result
    end

    BUILTINS = {
      Integer => %i[+ - * / % div modulo & | ^ < <= > >= == === <=> to_s abs magnitude succ next pred ~ -@],
      Numeric => %i[+@],
      BasicObject => %i[! != instance_eval],
      Range => %i[cover? include? member? ===],
      String => %i[+ to_s],
      Kernel => %i[eval binding],
      Binding => %i[eval],
      Module => %i[class_eval module_eval]
    }.freeze

    # CRuby can expose numeric operations through an internal builtin delegate.
    # An application method with a forged source path must not qualify.
    DELEGATES = {abs: :abs, magnitude: :abs, :~ => :~, :-@ => :-@}.freeze

    def builtin_identity?(impl)
      return false unless impl && impl.owner.equal?(Numeric) && impl.original_name == :+@ &&
        impl.source_location&.first == "<internal:numeric>" && defined?(RubyVM::InstructionSequence)
      seq = RubyVM::InstructionSequence.of(impl)
      seq && seq.absolute_path.nil? && seq.to_a.fetch(12).empty? &&
        seq.to_a.fetch(13).grep(Array) == [[:putself],[:leave]]
    end

    def builtin_integer?(impl,name)
      return false unless impl && impl.owner.equal?(Integer) && impl.original_name == DELEGATES.fetch(name)
      return true unless impl.source_location
      return false unless impl.source_location.first == "<internal:numeric>" && defined?(RubyVM::InstructionSequence)
      seq = RubyVM::InstructionSequence.of(impl)
      return false unless seq
      code = seq.to_a.fetch(13).grep(Array)
      code.size == 2 && code.last == [:leave] && code.first.first == :opt_invokebuiltin_delegate_leave &&
        code.first[1].is_a?(Hash) && code.first[1][:argc] == 0 && code.first[2] == 0
    end

    def initialize(plan)
      @plan = plan
      @less = Integer.instance_method(:<)
      @root = File.realpath(Dir.pwd)+"/"
      @hooks = []
      @active = {}
      @bindings = ObjectSpace::WeakMap.new
      # WeakMap values are weak too. Keep metadata, never the captured objects.
      @records = []
      @endpoints = {}
      @local_value = Binding.instance_method(:local_variable_get)
      @source_location = Binding.instance_method(:source_location)
      @lookup = Module.instance_method(:instance_method)
      @baseline = {}.compare_by_identity
      @labels = {}.compare_by_identity
      BUILTINS.each do |owner,names|
        @labels[owner] = owner.name
        @baseline[owner] = names.to_h do |name|
          impl = begin
            @lookup.bind_call(owner,name)
          rescue NameError
            nil
          end
          native = impl && impl.owner.equal?(owner) && impl.original_name == name && !impl.source_location
          native ||= owner.equal?(Integer) && DELEGATES.key?(name) && builtin_integer?(impl,name)
          native ||= owner.equal?(Numeric) && name == :+@ && builtin_identity?(impl)
          [name,native ? impl : nil]
        end
      end
      @dispatch = TracePoint.new(:call,:c_call,:b_call,:return,:b_return,:c_return,:raise) { |tp| observe_dispatch(tp) }
    end

    def compiled(seq)
      return if @plan.empty? || !seq.absolute_path
      path = File.realpath(seq.absolute_path)
      return unless path.start_with?(@root)
      rel = path.delete_prefix(@root)
      entries = @plan[rel]
      watch(seq,rel,entries) if entries
    rescue SystemCallError,ArgumentError,NotImplementedError
      nil
    end

    def watch(seq,path,entries)
      seq.each_child do |child|
        watch(child,path,entries)
        next unless entries.any? { |e| e.first == child.label }
        body = child.to_a
        next unless [:method,:block].include?(body[9])
        sites = entries.select { |name,loc,*| body[5] == name && body[4][:code_location] == loc }
        next if sites.empty?
        return if @hooks.size >= 512
        nodes = sites.map { |site| site[2] }
        keys = sites.flat_map { |site| site[3] }.uniq
        saved = sites.filter_map { |s| [s[2],s[5]] if s[5] }.to_h
        origins = sites.filter_map { |s| [s[2],s[6]] if s[6] }.to_h
        attach(child,path,nodes,keys,self.class.digest(body),sites.find { |s| s[4] }&.fetch(4),body[9],saved,origins)
      end
    end

    def attach(child,path,nodes,keys,digest,scope,kind,saved,origins)
      token = Object.new
      enter,leave = kind == :block ? [:b_call,:b_return] : [:call,:return]
      trace = TracePoint.new(enter,leave) do |tp|
        fiber = Fiber.current
        if tp.event == enter
          frame = {"iseq_sha256"=>digest,"tests"=>tests(tp,keys),"dispatch"=>[]}
          # Acquiring the binding during :script_compiled can detach eval writes.
          env = tp.binding if scope
          state = {layout:scope,saved:saved,origins:origins,produced:[]}
          (@active[fiber] ||= []) << [token,path,nodes,frame,env,state]
          @dispatch.enable unless @dispatch.enabled?
        elsif (frames = @active[fiber])
          if frames.last&.first.equal?(token)
            frames.pop[5][:produced].each { |record| record["returned"] = true }
          else
            frames.clear
          end
          @active.delete(fiber) if frames.empty?
          @dispatch.disable if @active.empty?
        end
      end
      trace.enable(target:child)
      @hooks << trace
    end

    # The caller and the compiled payload have separate dispatch evidence.
    PAYLOAD_METHODS = { "add"=>:+, "sub"=>:-, "mul"=>:*, "floorDiv"=>:/, "floorMod"=>:%, "successor"=>:succ,
      "bitAnd"=>:&, "bitOr"=>:|, "bitXor"=>:^,
      "absolute"=>:abs, "magnitude"=>:magnitude,
      "nextInt"=>:next, "predecessor"=>:pred, "positive"=>:+@, "negate"=>:-@, "complement"=>:~ }.freeze
    Transition = Struct.new(:env,:origin,:scope,:predicted,:calls,:raised)

    # Replay uses floor arithmetic, while TracePoint reports the original send.
    def payload_method(scope,index,operation)
      if operation == "floorDiv" || operation == "floorMod"
        name = operation == "floorDiv" ? :div : :modulo
        raw = scope.fetch("raw_instructions").fetch(index)
        return name if raw.eql?(["opt_send_without_block",{"mid"=>name.to_s,"flag"=>16,"orig_argc"=>1}])
      end
      PAYLOAD_METHODS[operation]
    end

    def payload_call?(tp,name)
      return false unless name && Integer === tp.self && tp.method_id == DELEGATES.fetch(name,name) && tp.callee_id == name
      owner = name == :+@ ? Numeric : Integer
      return false unless tp.defined_class.equal?(owner)
      impl = @baseline.fetch(owner)[name]
      impl && tp.event == (impl.source_location ? :call : :c_call) && @lookup.bind_call(Integer,name) == impl
    end

    def observe_dispatch(tp)
      active = @active[Fiber.current]&.last
      return unless active
      frame,state = active[3],active[5]
      if tp.event == :raise
        transition = state[:transition]
        if transition && GenEvalReplay::Fault === transition.predicted
          op = payload_method(transition.scope,transition.predicted.index,transition.predicted.operation)
          transition.raised = transition.raised.nil? && transition.calls == [] &&
            tp.defined_class.equal?(Integer) && tp.method_id == op && tp.callee_id == op &&
            Object.instance_method(:class).bind_call(tp.raised_exception).equal?(ZeroDivisionError)
        end
        return
      end
      pending = state.delete(:pending)
      if (transition = state[:transition])
        if tp.method_id == :eval && tp.event == :c_return
          state.delete(:transition)
          finish_eval(transition,tp.return_value)
        elsif [:call,:c_call,:b_call].include?(tp.event)
          # CRuby constructs the exception after the last expected integer send.
          constructing = GenEvalReplay::Fault === transition.predicted && transition.calls == [] &&
            transition.raised.nil? && tp.event == :c_call && tp.defined_class.equal?(Exception) &&
            %i[initialize exception backtrace].include?(tp.method_id)
          transition.calls = nil unless constructing || (transition.calls && payload_call?(tp,transition.calls.shift))
          # A nested eval return cannot be paired with the outer payload.
          state.delete(:transition) if tp.method_id == :eval
        end
        return
      end
      if tp.event == :c_return && tp.method_id == :binding && tp.callee_id == :binding &&
         tp.defined_class.equal?(Kernel) && Binding === tp.return_value &&
         @baseline[Kernel][:binding] == @lookup.bind_call(Kernel,:binding)
        state[:pending] = tp.return_value
        unless state[:origins].empty? || @records.size >= 10_000
          loc = caller_locations(2,1).first
          id = RubyVM::AbstractSyntaxTree.node_id_for_backtrace_location(loc)
          key,sha,layout = state[:origins][id]
          if key && sha == frame["iseq_sha256"] && loc.lineno == key[2] &&
             loc.absolute_path && File.realpath(loc.absolute_path) == @root + key[0]
            record = {"layout"=>layout,"key"=>key,"digest"=>sha,"instance"=>@records.size+1,"returned"=>false}
            @records << record
            state[:produced] << record
            @bindings[tp.return_value] = record
          end
        end
      elsif tp.event == :c_call && tp.method_id == :eval
        state[:explicit] = pending
      end
      return if [:return,:c_return,:b_return].include?(tp.event)
      return if frame["eval_entry"] || frame["changed_dispatch"]
      owner = tp.defined_class
      mid = tp.method_id
      if (owner.equal?(Integer) && DELEGATES.key?(tp.callee_id) && mid == DELEGATES[tp.callee_id]) ||
         (owner.equal?(Numeric) && mid == :+@ && tp.callee_id == mid)
        name = tp.callee_id
        expected = @baseline[owner][name]
        if Integer === tp.self && expected && [:call,:c_call].include?(tp.event) && @lookup.bind_call(Integer,name) == expected
          frame["dispatch"] |= ["#{@labels.fetch(owner)}##{name}"]
          return
        end
        frame["changed_dispatch"] = true
        return
      end
      expected = @baseline[owner]&.fetch(mid,nil)
      unless tp.event == :c_call && expected && tp.callee_id == mid &&
             @lookup.bind_call(owner,mid) == expected
        frame["changed_dispatch"] = true
        return
      end
      frame["dispatch"] |= ["#{@labels.fetch(owner)}##{mid}"]
      frame["eval_entry"] = mid.to_s if GenSourceAudit::EVAL.include?(mid)
    rescue StandardError
      transition.calls = nil if transition
      frame["changed_dispatch"] = true if frame
    end

    def projected_integer(binding,node)
      return node if Integer === node
      if String === node
        value = binding.local_variable_get(node)
        return Integer === value ? value : nil
      end
      op,l,r = node
      impl = @baseline[op == "+@" ? Numeric : Integer][op.to_sym]
      left = projected_integer(binding,l)
      if %w[abs succ next pred ~ +@ -@].include?(op)
        return impl.bind_call(left) if impl && left
        return
      end
      right = projected_integer(binding,r)
      impl.bind_call(left,right) if impl && left && right
    end

    def tests(tp,keys)
      binding = tp.binding
      keys.to_h do |key|
        name,cut = key.split(" < ",2)
        tree = GenGuardProjection.tree(name)
        return unless tree
        if cut
          value = projected_integer(binding,tree)
          return unless Integer === value && @less.source_location.nil?
          [key,@less.bind_call(value,Integer(cut))]
        else
          return unless String === tree
          value = binding.local_variable_get(tree)
          return unless true.equal?(value) || false.equal?(value)
          [key,value]
        end
      end
    rescue StandardError
      nil
    end

    def current(path,node)
      frame = @active[Fiber.current]&.last
      frame[3] if frame && frame[1] == path && frame[2].include?(node)
    end

    def scope_binding(path,node)
      frame = @active[Fiber.current]&.last
      return unless frame && frame[1] == path && frame[2].include?(node)
      if (name = frame[5][:saved][node])
        return if @local_value.source_location
        saved = @local_value.bind_call(frame[4],name)
        return unless Binding === saved
        record = @bindings[saved]
        if record
          record["ordinal"] = record.fetch("ordinal",0) + 1
          return [saved,true,record.dup]
        end
        source = @source_location.bind_call(saved) unless @source_location.source_location
        if source && @records.any? { |r| r["key"][2] == source.last && @root + r["key"][0] == File.expand_path(source.first) }
          return [nil,true,:untracked]
        end
        return
      end
      explicit = frame[5].delete(:explicit)
      [explicit || frame[4],!!explicit,nil,frame[5][:layout]]
    end

    # Integer projections stay in the child. Only the comparison crosses
    # the process boundary. Invalidate the previous endpoint at entry.
    def track_eval(context,scope)
      env,_,origin,layout = context
      input = projection(env)
      if origin
        id = origin.fetch("instance")
        previous = @endpoints.delete(id)
        scope["continuous"] = !!(input && (origin["ordinal"] == 1 || GenEvalReplay.matches?(input,previous)))
        layout = origin.fetch("layout")
      end
      return unless layout
      predicted = GenEvalReplay.predict(scope,input,layout,faults:true)
      code = scope.fetch("code")
      code = code.take(predicted.index+1) if GenEvalReplay::Fault === predicted
      calls = code.each_with_index.filter_map { |(op,*),i| payload_method(scope,i,op) }
      @active.fetch(Fiber.current).last[5][:transition] = Transition.new(env,origin,scope,predicted,calls)
    end

    def eval_state_matches?(scope,output,after,locals)
      # Only explicit bindings retain the eval-local frame after return.
      if scope["explicit"]
        added = output.first.take(locals.size)
        return false unless GenEvalScope.layout(added) == scope["inner"]
        after = [added + after.first,locals + after.last]
      end
      GenEvalReplay.matches?(output,after)
    end

    def finish_eval(transition,value)
      env,origin,scope,predicted,calls = transition.to_a
      id = origin&.fetch("instance")
      return if id && @records[id-1]["ordinal"] != origin["ordinal"]
      scope["comparison"] = "unavailable"
      if GenEvalReplay::Fault === predicted
        scope["exception_comparison"] = "changed_dispatch"
        return unless calls == []
        scope["exception_comparison"] = "exception_mismatch"
        return unless transition.raised && value.nil?
        scope["exception_comparison"] = "state_mismatch"
        output = projection(env)
        return unless output
        return unless eval_state_matches?(scope,output,predicted.after,predicted.locals)
        scope["exception_comparison"] = "matched"
        scope["fault_operation"] = predicted.operation
        retain_endpoint(id,origin,scope,predicted.locals,output)
        return
      end
      return unless predicted && GenEvalReplay.bounded?(value)
      output = projection(env)
      return unless output
      expected,after,locals = predicted
      scope["comparison"] = "return_mismatch"
      return unless GenEvalReplay.same?(value,expected)
      scope["comparison"] = "state_mismatch"
      return unless eval_state_matches?(scope,output,after,locals)
      scope["comparison"] = "changed_dispatch"
      return unless calls == []
      scope["comparison"] = "matched"
      retain_endpoint(id,origin,scope,locals,output)
      scope["completed"] = true
    end

    def retain_endpoint(id,origin,scope,locals,output)
      if id && scope["explicit"] && !locals.empty?
        shifted = origin.fetch("layout").map { |row| row.map { |i| i && i + locals.size } }
        @records[id-1]["layout"] = [locals.each_index.to_a] + shifted
      end
      @endpoints[id] = output if id
    end

    def projection(env)
      names = GenEvalScope::LOCAL_NAMES.bind_call(env)
      return if names.size > 64
      values = names.map do |name|
        value = @local_value.bind_call(env,name)
        next unless Integer === value
        return unless GenEvalReplay.bounded?(value)
        value
      end
      [names,values]
    rescue StandardError
      nil
    end

    def close
      @dispatch.disable
      @hooks.each(&:disable)
      @hooks.clear
      @active.clear
    end

    def self.bind(scan,doc)
      doc.fetch("events").each do |event|
        binding = event["candidate_binding"]
        next unless binding && binding["status"] == "observed" && binding["attribution"] == "node_id"
        unit = scan.units.fetch(binding.fetch("file_unit"))
        site = unit["dynamic"].find { |s| s["node_id"] == event.dig("caller","node_id") }
        next unless site && site["iseq_sha256"]
        event["guard_execution"] = compare(site,event["guard_frame"],binding["candidate_unit"])
      end
    end

    def self.compare(site,frame,candidate)
      reason = if !frame
                 "missing_frame"
               elsif frame["iseq_sha256"] != site["iseq_sha256"]
                 "different_iseq"
               elsif !frame["tests"]
                 "input_type"
               elsif frame["changed_dispatch"]
                 "changed_dispatch"
               elsif frame["eval_entry"] != site["kind"]
                 "missing_dispatch"
               elsif !%w[guard_bytecode guard_partition guard_correspondence].all? { |k| site.dig(k,"status") == "proved" }
                 "unproved_guard"
               else
                 matches = site["candidate_guards"].each_index.select do |i|
                   site["candidate_guards"][i].any? { |g| g <= frame["tests"] }
                 end
                 "selection_mismatch" unless matches.one? && site["candidates"][matches.first] == candidate
               end
      return {"status"=>"unknown","reason"=>reason} if reason
      {"status"=>"observed","scope"=>"method_iseq_and_guard","candidate_unit"=>candidate,
       "proof_sha256"=>site.dig("guard_bytecode","sha256")}
    end
  end
end
