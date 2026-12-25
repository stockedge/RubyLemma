# frozen_string_literal: true
require_relative "gen_audit"

module RailsFormal
  # An exceptional exit is not a string candidate. Keep this certificate
  # separate from the total candidate partition consumed by GenEvalSelection.
  class GenGuardException < GenSourceAudit
    MODEL = File.read(File.join(__dir__,"guard_exception.lean")).freeze
    OPS = {:+ => "add",:- => "sub",:* => "mul",:/ => "quot",:% => "rem"}.freeze
    REL = {:< => "lt",:<= => "le",:> => "gt",:>= => "ge",:== => "eq"}.freeze
    FAST = {opt_plus: :+,opt_minus: :-,opt_mult: :*,opt_div: :/,opt_mod: :%,
            opt_lt: :<,opt_le: :<=,opt_gt: :>,opt_ge: :>=,opt_eq: :==}.freeze

    def self.audit(source,path,dir,compiled:nil)
      scan = new
      scan.scan(source,path,compiled:compiled)
      scan.results(dir)
    end

    def visit_def_node(node)
      if @depth.zero? && Prism::StatementsNode === node.body
        loc = node.location
        seq = @methods[[loc.start_line,loc.start_column,loc.end_line,loc.end_column]]
        node.body.body.each do |call|
          next unless Prism::CallNode === call && call.name == :eval
          (@sites ||= []) << [node,call,seq]
        end
      end
      super
    end

    def results(dir)
      unit = units.first
      return [{"status"=>"unknown","reason"=>"source not compiled"}] unless unit && unit["status"] == "compiled"
      sites = Array(@sites).to_h { |tuple| [tuple[1].node_id,tuple] }
      unit.fetch("dynamic").select { |site| site["kind"] == "eval" }.each_with_index.map do |site,i|
        triple = sites[site["node_id"]]
        next {"line"=>site["line"],"status"=>"unknown","reason"=>"unsupported eval context"} unless triple
        node,call,seq = triple
        row = {"method"=>node.name.to_s,"line"=>call.location.start_line,
               "scope"=>"integer_eval_argument_or_zero_division","status"=>"unknown"}
        proof = catch(:unsupported) { certificate(node,call,seq) }
        if proof && !seq[12].empty?
          row["scope"] = seq[12].last.first == :ensure ? "integer_eval_argument_with_ensure" : "integer_eval_argument_with_rescue"
          row["assumption"] = "standard Ruby exception constants and class matching"
        end
        row.merge!(GenAudit.verify(dir,"exception_#{i}.lean",proof)) if proof
        row
      end
    end

    private

    def ensure_shape(ok)
      throw :unsupported,nil unless ok
    end

    def only(body)
      ensure_shape(Prism::StatementsNode === body && body.body.one?)
      body.body.first
    end

    def argument(call)
      ensure_shape(Prism::CallNode === call && !call.block && !call.safe_navigation? &&
                   call.arguments&.arguments&.one?)
      call.arguments.arguments.first
    end

    def bytes(value)
      ensure_shape(String === value && value.bytesize <= 8192)
      value.bytes.inspect
    end

    def expr(node,depth=0)
      ensure_shape(depth < 64 && (@budget -= 1) >= 0)
      case node
      when Prism::ParenthesesNode then expr(only(node.body),depth+1)
      when Prism::IntegerNode
        ensure_shape(node.value.bit_length <= 1024)
        "(.val (#{node.value} : Int))"
      when Prism::LocalVariableReadNode
        index = @args.index(node.name)
        ensure_shape(node.depth.zero? && index)
        "(.val _v#{index})"
      when Prism::CallNode
        rhs = argument(node)
        ensure_shape(OPS.key?(node.name))
        "(.bin .#{OPS[node.name]} #{expr(node.receiver,depth+1)} #{expr(rhs,depth+1)})"
      else throw :unsupported,nil
      end
    end

    def certificate(node,call,seq)
      ensure_shape(seq && seq[9] == :method && seq[5] == node.name.to_s)
      ensure_shape(only(node.body).equal?(call) && !call.receiver && node.parameters)
      params = node.parameters
      ensure_shape(params.child_nodes.compact == params.requireds && params.requireds.all?(Prism::RequiredParameterNode))
      @args = params.requireds.map(&:name)
      ensure_shape(@args.size.between?(1,32) && @args.uniq == @args &&
                   seq[10] == @args && seq[11] == {lead_num:@args.size})
      branch,handlers,cleanup = rescue_source(argument(call))
      ensure_shape(Prism::IfNode === branch && Prism::ElseNode === branch.subsequent)
      cmp = branch.predicate
      rhs = argument(cmp)
      ensure_shape(REL.key?(cmp.name))
      @budget = 256
      e = "(.bin .sub #{expr(cmp.receiver)} #{expr(rhs)})"
      yes,no = [branch,branch.subsequent].map do |arm|
        value = only(arm.statements)
        ensure_shape(Prism::StringNode === value)
        bytes(value.unescaped)
      end
      finalizer = cleanup ? expr(cleanup) : "(.val 0)"
      actual,observed,inline = decode(seq[13],seq[12],handlers,cleanup)
      inputs = @args.each_index.map { |i| "(_v#{i} : Int)" }.join(" ")
      arguments = @args.each_index.map { |i| "_v#{i}" }.join(" ")
      proof = <<~LEAN
        #{MODEL}
        open GuardException
        set_option maxRecDepth 4096
        theorem translation #{inputs} :
            #{actual} = Program.mk (emit #{e}) .#{REL[cmp.name]} #{yes} #{no} := by rfl
        theorem argumentOrException #{inputs} :
            execute #{actual} = source #{e} .#{REL[cmp.name]} #{yes} #{no} := by
          rw [translation #{arguments}]
          exact correspondence #{e} .#{REL[cmp.name]} #{yes} #{no}
        theorem zeroDivisionPath #{inputs} :
            execute #{actual} = .zeroDivision <-> GuardException.eval #{e} = none := by
          rw [translation #{arguments}]
          exact exceptionExactly #{e} .#{REL[cmp.name]} #{yes} #{no}
      LEAN
      return proof if handlers.empty? && !cleanup
      expected = handler_list(handlers.map { |_,hit,value| [hit,value] })
      proof << <<~LEAN
        theorem rescueTranslation : (#{observed} : Handlers) = #{expected} := by rfl
        theorem ensureTranslation #{inputs} : (#{inline} : List Ins) = emit #{finalizer} := by rfl
        theorem rescuedArgument #{inputs} :
            cleanup #{inline} (handle #{observed} (execute #{actual})) =
              match GuardException.eval #{finalizer} with
              | none => Outcome.zeroDivision
              | some _ =>
                match GuardException.eval #{e} with
                | some n => Outcome.argument (if test .#{REL[cmp.name]} n then #{yes} else #{no})
                | none =>
                  match (#{expected} : Handlers).find? Prod.fst with
                  | none => Outcome.zeroDivision
                  | some entry => Outcome.argument entry.2 := by
          rw [translation #{arguments}]
          exact orderedRecovery #{e} #{finalizer} .#{REL[cmp.name]} #{yes} #{no} #{expected}
      LEAN
    end

    def handler_list(rows)
      "[" + rows.map { |hit,value| "(#{hit},#{value})" }.join(",") + "]"
    end

    MATCHING = %i[ZeroDivisionError StandardError Exception].freeze
    OTHER = %i[ArgumentError TypeError RuntimeError NameError NoMethodError IOError RangeError].freeze

    def handler_arm(classes,fallback)
      ensure_shape(Prism::StringNode === fallback && classes.size <= 16)
      hit = classes.empty?
      matchers = classes.map do |klass|
        ensure_shape(Prism::ConstantReadNode === klass ||
                     (Prism::ConstantPathNode === klass && !klass.parent))
        ensure_shape(MATCHING.include?(klass.name) || OTHER.include?(klass.name))
        hit ||= MATCHING.include?(klass.name)
        path = Prism::ConstantReadNode === klass ? [klass.name] : [:"",klass.name]
        [:opt_getconstant_path,path]
      end
      matchers << [:putobject,StandardError] if classes.empty?
      [matchers,hit,bytes(fallback.unescaped)]
    end

    def rescue_source(node)
      node = only(node.body) while Prism::ParenthesesNode === node
      case node
      when Prism::RescueModifierNode
        [node.expression,[handler_arm([],node.rescue_expression)],nil]
      when Prism::BeginNode
        ensure_shape(!node.else_clause)
        handlers = []
        clause = node.rescue_clause
        while clause
          ensure_shape(!clause.reference && handlers.size < 16)
          handlers << handler_arm(clause.exceptions,only(clause.statements))
          clause = clause.subsequent
        end
        cleanup = only(node.ensure_clause.statements) if node.ensure_clause
        [only(node.statements),handlers,cleanup]
      else [node,[],nil]
      end
    end

    def instructions(body)
      ops = []
      labels = {}
      body.each do |item|
        case item
        when Integer then next
        when Symbol
          next if item.to_s.start_with?("RUBY_EVENT_")
          ensure_shape(item.to_s.start_with?("label_") && !labels.key?(item))
          labels[item] = ops.length
        when Array then ops << item
        else throw :unsupported,nil
        end
      end
      [ops,labels]
    end

    def rescue_bytes(table,labels,n,handlers)
      ensure_shape(table.size == 2 && table.first.size == 6)
      kind,child,start,stop,resume,depth = table.first
      ensure_shape(kind == :rescue && depth == 1 && labels[start] == 1 &&
                   labels[stop] == n-3 && labels[resume] == n-2 &&
                   table.last == [:retry,nil,stop,resume,start,depth])
      ensure_shape(Array === child && child[9..12] == [:rescue,[:$!],{},[]])
      body,targets = instructions(child[13])
      pc = 0
      rows = handlers.map do |matchers,hit,_|
        literal = pc + 4*matchers.length
        matchers.each_with_index do |matcher,i|
          ensure_shape(body[pc,3] == [[:getlocal_WC_0,3],matcher,[:checkmatch,3]])
          jump = body[pc+3]
          last = i == matchers.length-1
          ensure_shape(jump && jump.size == 2 && jump.first == (last ? :branchunless : :branchif) &&
                       targets[jump.last] == (last ? literal+2 : literal))
          pc += 4
        end
        ensure_shape(body[pc+1] == [:leave])
        value = literal_bytes(body[pc])
        pc += 2
        [hit,value]
      end
      ensure_shape(body[pc..] == [[:getlocal_WC_0,3],[:throw,0]])
      handler_list(rows)
    end

    def extract_cleanup(ops,labels,entry)
      ensure_shape(entry && entry.size == 6)
      kind,child,start,stop,resume,depth = entry
      first = labels[stop]
      ensure_shape(kind == :ensure && depth == 2 && labels[start] == 1 &&
                   first && first.between?(8,ops.length-4) && labels[resume] == ops.length-2)
      ensure_shape(Array === child && child[9..12] == [:ensure,[:$!],{},[]])
      unwind,targets = instructions(child[13])
      ensure_shape(targets.empty? && unwind.last(2) == [[:getlocal_WC_0,3],[:throw,0]])
      normal = ops.slice!(first,ops.length-2-first)
      ensure_shape(normal.last == [:pop])
      outer = normal.map { |ins| ins.first == :getlocal_WC_0 ? [:getlocal_WC_1,ins[1]] : ins }
      ensure_shape(unwind[0...-2] == outer)
      "[" + arithmetic(normal[0...-1]).join(",") + "]"
    end

    def literal_bytes(ins)
      ensure_shape(ins.size == 2 && [:putstring,:putchilledstring,:putobject].include?(ins[0]))
      bytes(ins[1])
    end

    def decode(body,table,handlers,cleanup)
      ops,labels = instructions(body)
      table = table.dup
      inline = cleanup ? extract_cleanup(ops,labels,table.pop) : "[.push 0]"
      n = ops.size
      ensure_shape(n.between?(10,264) && ops.first == [:putself] && ops.last == [:leave])
      observed = "[]"
      unless handlers.empty?
        observed = rescue_bytes(table,labels,n,handlers)
        cmp,branch,yes,jump,pop,no,nop,invoke = ops[-9,8]
        ensure_shape(pop == [:pop] && nop == [:nop])
        end_index = -9
        join = n-3
      else
        ensure_shape(table.empty?)
        cmp,branch,yes,jump,no,invoke = ops[-7,6]
        end_index = -7
        join = n-2
      end
      ensure_shape(branch == [:branchunless,branch[1]] && labels[branch[1]] == join-1 &&
                   jump == [:jump,jump[1]] && labels[jump[1]] == join)
      ensure_shape(send_name(invoke,20) == :eval)
      rel = REL[send_name(cmp,16)]
      ensure_shape(rel)
      outputs = [yes,no].map { |ins| literal_bytes(ins) }
      code = arithmetic(ops[1...end_index])
      # Normalize the comparison to a difference against zero.
      code << ".calc .sub"
      ["(Program.mk [#{code.join(',')}] .#{rel} #{outputs.join(' ')})",observed,inline]
    end

    def arithmetic(ops)
      ops.map do |ins|
        op,v = ins
        case op
        when :getlocal_WC_0
          ensure_shape(ins.size == 2 && Integer === v && v.between?(3,@args.size+2))
          ".push _v#{@args.size+2-v}"
        when :putobject_INT2FIX_0_,:putobject_INT2FIX_1_
          ensure_shape(ins.one?)
          op == :putobject_INT2FIX_0_ ? ".push 0" : ".push 1"
        when :putobject
          ensure_shape(ins.size == 2 && Integer === v && v.bit_length <= 1024)
          ".push (#{v} : Int)"
        else
          name = OPS[send_name(ins,16)]
          ensure_shape(name)
          ".calc .#{name}"
        end
      end
    end

    def send_name(ins,flag)
      op,info = ins
      ensure_shape(Hash === info && info == {mid:info[:mid],flag:flag,orig_argc:1})
      generic = (op == :send && ins == [:send,info,nil]) ||
                (op == :opt_send_without_block && ins.size == 2)
      ensure_shape(generic || (ins.size == 2 && FAST.key?(op) && FAST[op] == info[:mid]))
      info[:mid]
    end
  end
end
