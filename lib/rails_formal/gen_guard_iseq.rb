# frozen_string_literal: true

require_relative "gen_guard_replay"

module RailsFormal
  # Symbolic execution of a forward-only YARV method ending in eval.
  # Reject exception handlers, unknown sends, unresolved inputs and back edges.
  class GenGuardIseq
    CMP = {opt_lt: :<,opt_le: :<=,opt_gt: :>,opt_ge: :>=,opt_eq: :==}.freeze

    def certificate(seq,method,call,inputs,params,translation,tree,cases)
      catch(:unsupported) do
        reject unless seq && seq[9] == :method && seq[5] == method.name.to_s && seq[12].empty?
        names = method.parameters.requireds.map(&:name)
        reject unless seq[11] == {lead_num: names.size} && seq[10].take(names.size) == names
        @size = seq[10].size
        @kind = call.name
        locals = {}
        names.each_with_index do |name,i|
          type,id = inputs[name.to_s]
          locals[@size + 2 - i] = type == :bool ? [:bool,"(#{id} = true)"] : [:int,id] if id
        end
        @code = []
        @labels = {}
        seq[13].each do |op|
          case op
          when Array then @code << op
          when Symbol
            next if op.to_s.start_with?("RUBY_EVENT_")
            reject if @labels.key?(op)
            @labels[op] = @code.size
          when Integer then next
          else reject
          end
        end
        @fuel = 4096
        @rows = []
        walk(0,[],locals,"True",[])
        reject if @rows.empty?
        paths = @rows.map(&:first).reduce { |p,q| "(Or #{p} #{q})" }
        replay = GenGuardReplay.new(seq,inputs,@kind)
        text = replay.program + "\n#{translation}\ntheorem bytecodeCoverage #{params} : #{paths} := by\n  #{cases.join}simp <;> omega\n"
        simplify = cases.size > 1 ? "simp at *" : "simp_all"
        @rows.each_with_index do |(path,result,hints),i|
          text << replay.theorem(i,params,path,result,hints)
          text << "theorem bytecodePath#{i} #{params} (h : #{path}) : RubyText.run #{tree} = #{result} := by\n" \
            "  rw [astTranslation]\n  repeat' first | split | rfl | (exfalso; #{cases.join}#{simplify} <;> omega)\n"
          reject if text.bytesize > 262144
        end
        text << replay.completeness(@rows,params,inputs,tree)
        text << replay.soundness(@rows,params,inputs,tree)
        reject if text.bytesize > 262144
        yield text,replay.replay_call if block_given?
        text
      end
    end

    private

    def reject
      throw :unsupported,nil
    end

    def take(stack,type)
      value = stack.pop
      reject unless value && value.first == type
      value.fetch(1)
    end

    def constant(value)
      case value
      when Integer
        reject if value.bit_length > 1024
        [:int,"(#{value} : Int)",value]
      when String
        reject if value.bytesize > 65536
        [:text,"([#{value.bytes.join(',')}] : List UInt8)"]
      when Range
        reject unless [value.begin,value.end].compact.all?(Integer)
        [:range,value]
      else reject
      end
    end

    def check_send(info,mid,n,flag = 16)
      reject unless info == {mid: mid,flag: flag,orig_argc: n}
    end

    def membership(stack,info)
      x = take(stack,:int)
      type,value = stack.pop
      if info[:mid] == :===
        check_send(info,:===,1,20)
        return [:bool,"(#{value} = #{x})"] if type == :int
      else
        reject unless %i[cover? include? member?].include?(info[:mid])
        check_send(info,info[:mid],1)
      end
      reject unless type == :range
      conditions = []
      conditions << "(#{constant(value.begin).fetch(1)} <= #{x})" if value.begin
      conditions << "(#{x} #{value.exclude_end? ? '<' : '<='} #{constant(value.end).fetch(1)})" if value.end
      reject if conditions.empty?
      [:bool,conditions.reduce { |a,b| "(And #{a} #{b})" }]
    end

    def walk(pc,stack,locals,path,hints)
      loop do
        reject if (@fuel -= 1) < 0 || stack.size > 128 || path.bytesize > 16384
        insn = @code.fetch(pc)
        op,arg = insn
        if op == :send
          reject unless insn.size == 3 && insn.last.nil?
          op = CMP.key(arg[:mid]) || {:+ => :opt_plus, :- => :opt_minus, :* => :opt_mult, :/ => :opt_div, :% => :opt_mod, :! => :opt_not}.fetch(arg[:mid],:opt_send_without_block)
        end
        pc += 1
        case op
        when :putobject,:putstring,:putchilledstring then stack << constant(arg)
        when :putobject_INT2FIX_0_ then stack << constant(0)
        when :putobject_INT2FIX_1_ then stack << constant(1)
        when :putself then stack << [:self,nil]
        when :getlocal_WC_0 then stack << locals.fetch(arg)
        when :setlocal_WC_0
          reject unless (3..@size+2).cover?(arg) && !stack.empty?
          locals[arg] = stack.pop
        when :topn,:dup
          n = op == :dup ? 0 : arg
          reject unless n >= 0
          stack << stack.fetch(-1-n)
        when :pop then reject unless stack.pop
        when :jump,:branchif,:branchunless
          target = @labels.fetch(arg)
          reject unless target >= pc
          if op == :jump
            pc = target
          else
            test = take(stack,:bool)
            test = "(Not #{test})" if op == :branchunless
            walk(target,stack.dup,locals.dup,"(And #{path} #{test})",hints+[1])
            hints = hints+[0]
            path = "(And #{path} (Not #{test}))"
          end
        when :opt_case_dispatch
          # Check both the integer jump table and the sequential === fallback.
          x = take(stack,:int)
          reject unless Array === arg && arg.size.even? && arg.size.between?(2,62)
          missed = path
          arg.each_slice(2).with_index do |(key,label),index|
            target = @labels.fetch(label)
            reject unless Integer === key && target >= pc
            hit = "(#{x} = #{constant(key).fetch(1)})"
            walk(target,stack.dup,locals.dup,"(And #{path} #{hit})",hints+[index+2])
            missed = "(And #{missed} (Not #{hit}))"
          end
          other = @labels.fetch(@code[pc-1].fetch(2))
          reject unless other >= pc
          walk(other,stack.dup,locals.dup,missed,hints+[1])
          hints = hints+[0]
        when :opt_neq
          check_send(arg,:==,1)
          check_send(@code[pc-1].fetch(2),:!=,1)
          y = take(stack,:int)
          x = take(stack,:int)
          stack << [:bool,"(Not (#{x} = #{y}))"]
        when *CMP.keys
          mid = CMP.fetch(op)
          check_send(arg,mid,1)
          y = take(stack,:int)
          x = take(stack,:int)
          stack << [:bool,"(#{x} #{mid == :== ? '=' : mid} #{y})"]
        when :opt_not
          check_send(arg,:!,0)
          stack << [:bool,"(Not #{take(stack,:bool)})"]
        when :objtostring
          check_send(arg,:to_s,0,20)
          original = stack.pop
          reject unless original && [:text,:int].include?(original.first)
          stack << [:converted,original]
        when :anytostring
          original = take(stack,:converted)
          reject unless stack.pop == original
          type,value = original
          stack << [:text,type == :text ? value : "(toString #{value}).toUTF8.data.toList"]
        when :opt_div,:opt_mod
          sign = op == :opt_div ? :/ : :%
          check_send(arg,sign,1)
          type,_,d = stack.pop
          reject unless type == :int && Integer === d && !d.zero?
          x = take(stack,:int)
          x = "(-#{x})" if d.negative?
          term = "(#{x} #{sign} (#{d.abs} : Int))"
          stack << [:int,sign == :% && d.negative? ? "(-#{term})" : term]
        when :concatstrings,:opt_plus,:opt_minus,:opt_mult
          if [:opt_minus,:opt_mult].include?(op) || (op == :opt_plus && stack.last&.first == :int)
            sign = {opt_minus: :-,opt_mult: :*,opt_plus: :+}.fetch(op)
            check_send(arg,sign,1)
            y = take(stack,:int)
            x = take(stack,:int)
            reject if x.bytesize + y.bytesize > 16384
            stack << [:int,"(#{x} #{sign} #{y})"]
            next
          end
          check_send(arg,:+,1) if op == :opt_plus
          count = op == :opt_plus ? 2 : arg
          reject unless count.between?(1,stack.size)
          parts = Array.new(count) { take(stack,:text) }.reverse
          reject if parts.sum(&:bytesize) > 262144
          stack << [:text,parts.reduce { |a,b| "(#{a} ++ #{b})" }]
        when :opt_succ
          reject unless insn.eql?([:opt_succ,{mid: :succ,flag:16,orig_argc:0}])
          stack << [:int,"(#{take(stack,:int)} + (1 : Int))"]
        when :opt_send_without_block
          if %i[next pred].include?(arg[:mid])
            reject unless insn.eql?([:opt_send_without_block,{mid:arg[:mid],flag:16,orig_argc:0}])
            stack << [:int,"(#{take(stack,:int)} #{arg[:mid] == :pred ? '-' : '+'} (1 : Int))"]
            next
          end
          if %i[+@ -@].include?(arg[:mid])
            reject unless insn.eql?([:opt_send_without_block,{mid:arg[:mid],flag:16,orig_argc:0}])
            term = take(stack,:int)
            stack << [:int,arg[:mid] == :-@ ? "(-#{term})" : term]
            next
          end
          if arg[:mid] == :~
            reject unless insn.eql?([:opt_send_without_block,{mid: :~,flag:16,orig_argc:0}])
            stack << [:int,"(-#{take(stack,:int)} - (1 : Int))"]
            next
          end
          if %i[abs magnitude].include?(arg[:mid])
            reject unless insn.size == (insn.first == :send ? 3 : 2)
            check_send(arg,arg[:mid],0)
            stack << [:int,"(Int.ofNat (Int.natAbs #{take(stack,:int)}))"]
            next
          end
          if arg[:mid] == @kind
            check_send(arg,@kind,1,20)
            output = take(stack,:text)
            reject unless stack == [[:self,nil]] && pc == @code.size-1 && @code.last == [:leave]
            reject if @rows.size >= 32
            @rows << [path,output,hints]
            return
          end
          stack << membership(stack,arg)
        else reject
        end
      end
    end
  end
end
