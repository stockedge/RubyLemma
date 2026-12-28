# frozen_string_literal: true

require_relative "yarv_constructor_flow"

module RailsFormal
  # Closed class with a pure arithmetic constructor and immutable integer fields.
  class YarvClassMatcher
    include YarvConstructorFlow
    B = YarvSourceBridge
    IMPORT = CrubyYarvImporter
    MODEL = File.read(File.join(__dir__,"yarv_class_matcher.lean"),encoding:"UTF-8")
    METHODS = {matches?: :match, does_not_match?: :match_when_negated}.freeze
    MESSAGES = %i[failure_message failure_message_when_negated description].freeze

    def initialize(source,node,outcomes:false,constructor_outcomes:false)
      @source = source
      @outcomes = outcomes
      @constructor_outcomes = outcomes && constructor_outcomes
      @divisors = []
      raise ArgumentError unless Prism::ConstantReadNode === node.constant_path && !node.superclass &&
        Prism::StatementsNode === node.body
      @name = node.constant_path.name.to_s
      @compiled = RubyVM::InstructionSequence.compile(source,"<matcher>","<matcher>",1,
        inline_const_cache:false,peephole_optimization:false,specialized_instruction:true)
      classes = @compiled.to_a[13].grep(Array).select { |op| op.first == :defineclass }
      raise ArgumentError unless classes.one? && classes.first[1] == node.constant_path.name
      methods = classes.first[2][13].grep(Array).select { |op| op.first == :definemethod }
      @methods = {}
      raise ArgumentError unless methods.size == node.body.body.size
      node.body.body.zip(methods).each do |decl,(_,name,seq)|
        raise ArgumentError unless Prism::DefNode === decl && !decl.receiver && decl.name == name &&
          !@methods.key?(name) && seq[9] == :method && seq[4][:node_id] == decl.node_id &&
          seq[10] == decl.locals && seq[12].empty?
        params = decl.parameters
        raise ArgumentError if params && (params.compact_child_nodes != params.requireds ||
          !params.requireds.all? { |p| Prism::RequiredParameterNode === p })
        names = params ? params.requireds.map(&:name) : []
        raise ArgumentError unless seq[11].fetch(:lead_num,0) == names.size &&
          (seq[11].keys - [:lead_num,:use_block]).empty?
        if MESSAGES.include?(name)
          raise ArgumentError unless names.empty? && Prism::StatementsNode === decl.body &&
            decl.body.body.one? && Prism::StringNode === decl.body.body.first
        elsif name != :initialize && !METHODS.key?(name)
          raise ArgumentError
        end
        @methods[name] = [decl,seq,names]
      end
      raise ArgumentError unless @methods.key?(:matches?)
      @init_slots = 0
      @fields,@init,@captures = {},[],[]
      constructor(*@methods.fetch(:initialize)) if @methods.key?(:initialize)
    end

    Field = Struct.new(:term,:source,:ops,:description)
    ARITHMETIC = {:+ => :opt_plus, :- => :opt_minus, :* => :opt_mult, :/ => :opt_div, :% => :opt_mod}.freeze

    def field_expression(node,depth=0)
      raise ArgumentError if depth > 48
      case node
      when Prism::ParenthesesNode
        raise ArgumentError unless Prism::StatementsNode === node.body && node.body.body.one?
        field_expression(node.body.body.first,depth+1)
      when Prism::InstanceVariableReadNode
        @fields[node.name] || raise(ArgumentError)
      when Prism::IntegerNode
        n = node.value
        Field.new("(.const (#{n}))","(.litInt (#{n}))",[[:putobject,n]],{"literal"=>n})
      when Prism::LocalVariableReadNode
        @locals[node.name] || raise(ArgumentError)
      when Prism::CallNode
        op = ARITHMETIC[node.name]
        raise ArgumentError unless op && !node.block && !node.safe_navigation? && node.arguments&.arguments&.one?
        left = field_expression(node.receiver,depth+1)
        right = field_expression(node.arguments.arguments.first,depth+1)
        combine_fields(node.name,left,right)
      else raise ArgumentError
      end
    end

    def combine_fields(operator,left,right)
      op = ARITHMETIC[operator] || raise(ArgumentError)
      raise ArgumentError if left.ops.size + right.ops.size >= 256
      if B::QUOTIENT_OPS.key?(operator)
        raise ArgumentError unless @constructor_outcomes
        @divisors << right
      end
      kind = B::QUOTIENT_OPS[operator] || B::BINARY.fetch(operator)
      instruction = [op,{mid:operator,flag:16,orig_argc:1}]
      Field.new("(.#{kind} #{left.term} #{right.term})","(.#{kind} #{left.source} #{right.source})",
        left.ops + right.ops + [instruction],{"op"=>kind,"args"=>[left.description,right.description]})
    end

    def constructor(decl,seq,names)
      @captures = names
      @init_slots = decl.locals.size
      raise ArgumentError unless decl.locals.take(names.size) == names && Prism::StatementsNode === decl.body
      # Snapshot expressions, not mutable slot references. A later write must
      # not retroactively alter a field or an earlier copy of that local.
      @locals = names.each_with_index.to_h do |name,index|
        [name,Field.new("(.arg #{index})","(.var #{index})",[[:getlocal_WC_1,names.size+2-index]],index)]
      end
      if decl.body.body.any? { |stmt| conditional?(stmt) }
        prepare_flow(decl.body.body,seq)
      else
        decl.body.body.each { |write| apply_write(write) }
        @init = seq[13].grep(Array).map { |op| init_instruction(op) }
      end
    end

    def apply_write(write)
      case write
      when Prism::InstanceVariableWriteNode
        raise ArgumentError if @fields.key?(write.name)
        @fields[write.name] = field_expression(write.value)
      when Prism::LocalVariableWriteNode
        raise ArgumentError unless write.depth.zero?
        @locals[write.name] = field_expression(write.value)
      when Prism::LocalVariableOperatorWriteNode
        raise ArgumentError unless write.depth.zero? && @locals.key?(write.name)
        @locals[write.name] = combine_fields(write.binary_operator,@locals.fetch(write.name),field_expression(write.value))
      else raise ArgumentError
      end
    end

    def init_instruction(op)
      case op.first
      when :getlocal_WC_0,:setlocal_WC_0
        raise ArgumentError unless op.size == 2 && Integer === op.last && op.last.between?(3,@init_slots+2)
        op.first == :getlocal_WC_0 ? ".load #{op.last}" : ".assign #{op.last}"
      when :putobject
        raise ArgumentError unless op.size == 2 && Integer === op.last
        ".push (#{op.last})"
      when :putobject_INT2FIX_0_,:putobject_INT2FIX_1_
        raise ArgumentError unless op.one?
        op.first == :putobject_INT2FIX_0_ ? ".push 0" : ".push 1"
      when *ARITHMETIC.values
        mid = ARITHMETIC.key(op.first)
        raise ArgumentError unless op == [op.first,{mid:mid,flag:16,orig_argc:1}]
        return ".#{B::QUOTIENT_OPS[mid]}" if B::QUOTIENT_OPS.key?(mid) && @constructor_outcomes
        ".#{B::BINARY.fetch(mid)}"
      when :getinstancevariable
        ".read #{field_id(op)}"
      when :setinstancevariable
        ".store #{field_id(op)}"
      when :dup,:leave
        raise ArgumentError unless op.one?
        ".#{op.first}"
      else raise ArgumentError
      end
    end

    def field_id(op)
      raise ArgumentError unless op.size == 3 && Integer === op.last
      (@field_names || @fields.keys).index(op[1]) || raise(ArgumentError)
    end

    def prepare
      return flow_predicates if @routes
      METHODS.filter_map do |name,mid|
        next unless @methods.key?(name)
        [mid,predicate(name,mid,*@methods.fetch(name))]
      end.to_h
    end

    def predicate(name,mid,decl,seq,actual)
      raise ArgumentError unless actual.one? && Prism::StatementsNode === decl.body
      params = @captures + actual
      raise ArgumentError unless params.uniq == params
      count = @captures.size
      scope = @fields.transform_values { |field| [field.source,:int] }
      decl.locals.each_with_index { |local,i| scope[local] = [count+i,i.zero? ? :int : nil] }
      tree = B.decision(decl.body,scope,outcomes:@outcomes ? :predicate : false)
      # Expand only immutable, pure fields. Retain each original read in
      # methodCode so Lean can independently reconstruct the expanded program.
      block = seq.dup
      block[9] = :block
      fields_at = {}
      pc = 0
      block[13] = seq[13].flat_map do |op|
        next [op] if Integer === op || (Symbol === op && op.to_s.start_with?("RUBY_EVENT_"))
        raise ArgumentError if Array === op && op.first == :getlocal_WC_1
        if Array === op && op.first == :getinstancevariable
          expanded = @fields.fetch(op[1]).ops
          fields_at[pc] = [field_id(op),expanded.size]
          pc += expanded.size
          expanded
        else
          pc += 1
          [op]
        end
      end
      raw = B.check_block(block,actual,branches:true,locals:decl.locals,captures:count,integer_unary:true)
      raise ArgumentError unless raw.size == pc
      method = []
      pos = 0
      while pos < raw.size
        if fields_at.key?(pos)
          id,length = fields_at.fetch(pos)
          method << ".inl #{id}"
          pos += length
        else
          method << ".inr (#{raw[pos]})"
          pos += 1
        end
      end
      imported = IMPORT.import_block(block,params.map(&:to_s),decl.body.slice,captures:@captures,integer_unary:true)
      code = imported.fetch("instructions")
      generator = @outcomes ? B.method(:branch_outcome_proof) : B.method(:decision_proof)
      proof = generator.call(tree,code,raw,count+decl.locals.size,params.size,captures:count)
      method_body = "[#{method.join(',')}]"
      if B.unary_proc?(raw)
        proof += <<~LEAN
          def expandMethodCall : Sum Nat ProcInsn -> List (Sum Nat ProcInsn)
            | .inl field => [.inl field]
            | .inr op => (expandProcCall op).map Sum.inr
        LEAN
        proof += "def originalMethod : List (Sum Nat ProcInsn) := #{method_body}\n"
        method_body = "originalMethod.flatMap expandMethodCall"
      end
      fields = @fields.map { |key,field| "(#{(@field_names || @fields.keys).index(key)},#{field.term})" }.reverse
      checks = @divisors.map { |d| "if FieldExpr.value args #{d.term} = 0 then none else " }.join
      proof += "\ndef initSlots : Nat := #{@init_slots}\n" + MODEL + "\n" + <<~LEAN
        def initCode : List InitOp := [#{@init.join(',')}]
        def methodCode : List (Sum Nat ProcInsn) := #{method_body}
        theorem constructorAgreement :
            construct #{count} initCode [] [] = some [#{fields.join(',')}] := by rfl
        def sourceFields (args : Nat → Int) : Option (List (Nat × Int)) :=
          #{checks}(construct #{count} initCode [] []).map
            (fun fs => fs.map (fun pair => (pair.1, FieldExpr.value args pair.2)))
        theorem constructorValues (args : Nat → Int) :
            runInit #{count} args initCode [] [] = sourceFields args := by
          unfold sourceFields
          rw [constructorAgreement]
          rfl
        theorem decodedMethod :
            decodeMethod #{count} #{decl.locals.size} initCode methodCode = some emitted := by
          unfold decodeMethod
          rw [constructorAgreement]
          rfl
      LEAN
      if @outcomes
        proof << <<~LEAN
          def methodEnv (args : Nat → Int) (i : Nat) :=
            if i < #{params.size} then YarvVal.int (args i) else YarvVal.nilVal
          def classSource (args : Nat → Int) : Option YarvVal :=
            (sourceFields args).bind fun _ => sourceTree.denote (methodEnv args)
          def classRun (args : Nat → Int) : YarvOutcome :=
            match runInit #{count} args initCode [] [] with
            | none => .raised "ZeroDivisionError"
            | some _ => evalYarv emitted.length emitted (methodEnv args)
          theorem classAgreement (args : Nat → Int) :
              classRun args = arithmeticResult (classSource args) := by
            unfold classRun classSource
            rw [constructorValues]
            cases sourceFields args with
            | none => rfl
            | some fs =>
              have run := (rawBranchOutcome args).2
              rw [← ProcPlan.expand_denote] at run
              exact run
          theorem methodOutcome (args : Nat → Int) :
              runInit #{count} args initCode [] [] = sourceFields args ∧
              decodeMethod #{count} #{decl.locals.size} initCode methodCode = some emitted ∧
              matcherResult (classRun args) = some (sourceMatcherResult (classSource args)) :=
            ⟨constructorValues args, decodedMethod, by rw [classAgreement,matcherResult_eq]⟩
        LEAN
      end
      scope_name = @outcomes ? "integer_rspec_class_outcomes" : "integer_rspec_class_method"
      info = {"scope"=>scope_name,"block"=>mid.to_s,"method"=>name.to_s,
        "matcher"=>@name,"params"=>params.map(&:to_s),"captures"=>@captures.map(&:to_s),
        "constructor_slots"=>@init_slots,"fields"=>@fields.transform_keys(&:to_s).transform_values(&:description),"local_slots"=>decl.locals.size,
        "line"=>decl.location.start_line,"runtime"=>imported["runtime"],"instructions"=>code,
        "source_sha256"=>Digest::SHA256.hexdigest(@source),
        "iseq_sha256"=>Digest::SHA256.hexdigest(@compiled.to_binary)}
      info["constructor_divisors"] = @divisors.map(&:description) unless @divisors.empty?
      [info,proof]
    end
  end
end
