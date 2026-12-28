# frozen_string_literal: true

module RailsFormal
  module YarvArrayExpression
    module_function

    CALLS = {opt_length: [:length,0], opt_size: [:size,0], opt_empty_p: [:empty?,0], opt_aref: [:[],1]}.freeze

    def raw_block(block,names,captures:nil)
      bridge = YarvSourceBridge
      bridge.check_block_header(block,names,names)
      raise ArgumentError unless block.fetch(12) == []
      block.fetch(13).flat_map do |ins|
        op = ins.first if Array === ins
        if op == :getlocal_WC_1 && captures
          raise ArgumentError unless ins.size == 2 && Integer === ins.last && ins.last.between?(3,captures+2)
          [".capture #{ins.last}"]
        elsif op == :newarray
          raise ArgumentError unless ins.size == 2 && Integer === ins.last && ins.last >= 0
          [".build #{ins.last}"]
        elsif op == :opt_newarray_send
          raise ArgumentError unless ins.size == 3 && Integer === ins[1] && ins[1].positive? &&
            ins[2].eql?(6) && CrubyYarvImporter.array_include_layout?
          [".newSend #{ins[1]} 6"]
        elsif op == :send
          mid,_,operand = CrubyYarvImporter.comparison_block(ins,captures || 0,names.size)
          call = ins[2][13].grep(Array)[-2]
          records = call.drop(1).map { |m| %("#{m[:mid]}" #{m[:flag]} #{m[:orig_argc]}) }
          tag = call.first == :opt_neq ? "compare2" : "compare"
          body = %([#{operand.join(",")},.#{tag} "#{call[0]}" #{records.join(" ")},.leave])
          [%(.blockSend "#{mid}" #{ins[1][:flag]} #{ins[1][:orig_argc]} #{body})]
        elsif op == :opt_send_without_block
          raise ArgumentError unless Hash === ins[1]
          mid = ins[1][:mid]
          argc = mid == :include? ? 1 : 0
          raise ArgumentError unless (mid == :include? || CrubyYarvImporter::ARRAY_TESTS.key?(mid)) &&
            ins.eql?([op,{mid:mid,flag:16,orig_argc:argc}])
          [%(.call "opt_send_without_block" #{mid.to_s.dump} 16 #{argc})]
        elsif op == :duparray || op == :opt_duparray_send
          values = ins[1]
          fused = op == :opt_duparray_send
          raise ArgumentError unless ins.drop(2).eql?(fused ? [:include?,1] : []) && Array === values && !values.empty?
          terms = values.map do |v|
            raise ArgumentError unless Integer === v || true.equal?(v) || false.equal?(v) || nil.equal?(v)
            CrubyYarvImporter.lean_val(CrubyYarvImporter.encode_val(v))
          end
          list = "[#{terms.join(',')}]"
          [fused ? %(.dupSend #{list} "include?" 1) : ".duplicate #{list}"]
        elsif ins == [:putnil]
          [".pushNil"]
        elsif CALLS.key?(op)
          mid,argc = CALLS.fetch(op)
          raise ArgumentError unless ins.eql?([op,{mid:mid,flag:16,orig_argc:argc}])
          [".call #{op.to_s.dump} #{mid.to_s.dump} 16 #{argc}"]
        else
          bridge.check_block_segment([ins],locals:names).map { |term| ".plain (#{term})" }
        end
      end
    end

    def comparison_term(node,scope,parameter)
      node = YarvSourceBridge.sole_expression(node)
      case node
      when Prism::IntegerNode
        ["(.literal (#{node.value}))",false]
      when Prism::ItLocalVariableReadNode
        raise ArgumentError unless parameter == :it
        [".element",true]
      when Prism::LocalVariableReadNode
        return [".element",true] if node.depth.zero? && node.name == parameter
        raise ArgumentError unless node.depth.positive? && scope[node.name]&.last == :int
        ["(.localSlot #{scope.fetch(node.name).first})",false]
      when Prism::CallNode
        if node.name == :-@ && !node.arguments && !node.block && !node.safe_navigation?
          value,used = comparison_term(node.receiver,scope,parameter)
          return ["(.bin .minus (.literal 0) #{value})",used]
        end
        op = CrubyYarvImporter::ARRAY_ARITH[node.name]
        raise ArgumentError unless op && !node.block && !node.safe_navigation? && node.arguments&.arguments&.one?
        left,l = comparison_term(node.receiver,scope,parameter)
        right,r = comparison_term(node.arguments.arguments.first,scope,parameter)
        ["(.bin .#{op} #{left} #{right})",l || r]
      else
        raise ArgumentError
      end
    end

    def comparison_parameter(block)
      case block.parameters
      when Prism::ItParametersNode
        raise ArgumentError unless block.locals.empty?
        :it
      when Prism::NumberedParametersNode
        raise ArgumentError unless block.parameters.maximum == 1 && block.locals == [:_1]
        :_1
      when Prism::BlockParametersNode
        params = block.parameters.parameters
        raise ArgumentError unless block.parameters.locals.empty? && params &&
          params.compact_child_nodes == params.requireds && params.requireds.one? &&
          Prism::RequiredParameterNode === params.requireds.first && block.locals == [params.requireds.first.name]
        params.requireds.first.name
      else
        raise ArgumentError
      end
    end

    def translate(node,scope)
      raise ArgumentError if node.safe_navigation?
      if node.block
        block = node.block
        raise ArgumentError unless CrubyYarvImporter::ARRAY_TESTS.key?(node.name) && Prism::BlockNode === block
        parameter = comparison_parameter(block)
        body = YarvSourceBridge.sole_expression(block.body)
        raise ArgumentError unless Prism::CallNode === body && !body.block && !body.safe_navigation? &&
          (cmp = CrubyYarvImporter::ARRAY_CMPS[body.name]) && body.arguments&.arguments&.one?
        lhs,left_item = comparison_term(body.receiver,scope,parameter)
        rhs,right_item = comparison_term(body.arguments.arguments.first,scope,parameter)
        # Exclude predicates independent of the item and identical operand trees.
        raise ArgumentError unless (left_item || right_item) && lhs != rhs
        comparison = [cmp,lhs,rhs]
      end
      items = YarvSourceBridge.sole_expression(node.receiver).elements
      integer = lambda do |arg|
        expr,type = YarvSourceBridge.expression(arg,scope)
        raise ArgumentError unless type == :int
        expr
      end
      case node.name
      when :length,:size,:empty?,*CrubyYarvImporter::ARRAY_TESTS.keys
        raise ArgumentError if node.arguments
      when :include?
        raise ArgumentError unless node.arguments&.arguments&.one?
        needle = translate_items(node.arguments.arguments,scope).first.first
      when :[]
        raise ArgumentError unless node.arguments&.arguments&.one?
        index = integer.call(node.arguments.arguments.first)
      else raise ArgumentError
      end
      expressions,literal,kind = translate_items(items,scope)
      raise ArgumentError if comparison && kind != "integer_array_expression"
      [expressions,index,literal,node.name,needle,comparison,kind]
    end

    def translate_items(items,scope)
      literal = !items.empty?
      integers = true
      nested = false
      expressions = items.map do |item|
        atom = YarvSourceBridge.sole_expression(item)
        if Prism::ArrayNode === atom
          literal = false
          nested = true
          next translate_items(atom.elements,scope).first
        end
        if Prism::NilNode === atom
          integers = false
          next nil
        end
        literal = false unless Prism::IntegerNode === atom || Prism::TrueNode === atom || Prism::FalseNode === atom
        expr,type = YarvSourceBridge.expression(item,scope)
        raise ArgumentError unless [:int,:bool].include?(type)
        integers = false if type == :bool
        expr
      end
      kind = nested ? "nested" : (integers ? "integer" : "scalar")
      [expressions,literal,"#{kind}_array_expression"]
    end

    def item_terms(items)
      items.map do |expr|
        case expr
        when Array then ".nested [#{item_terms(expr).join(',')}]"
        when nil then ".nilItem"
        else ".expr #{expr}"
        end
      end
    end

    def index_limit
      1 << ([0].pack("l!").bytesize * 8 - 1)
    end

    def support
      File.read(File.join(__dir__,"yarv_array_expression.lean"),encoding:"UTF-8")
    end

    def proof(source,imported,raw,names,captures:nil)
      items,index,literal,method,needle,comparison = source
      ops = imported.fetch("instructions").map { |ins| CrubyYarvImporter.lean_instr(ins) }
      terms = item_terms(items)
      pushes = "  apply AtPC.nestedArray sourceItems (itemValues env) _ emittedMatches rfl"
      prefix = "compileArrayItems sourceItems"
      if method == :include?
        send_op = imported.fetch("instructions").fetch(-2).fetch("op")
        operands,values,last = case send_op
        when "arrayInclude"
          ["sourceItems","itemValues env",".arrayInclude sourceItems.length"]
        when "literalInclude"
          raise ArgumentError unless literal
          ["[]","[]",".literalInclude ((sourceItems.mapM ArrayItem.literal).getD [])"]
        when "arrayMember"
          ["[.nested sourceItems]","[.arr (itemValues env)]",".arrayMember"]
        else raise ArgumentError
        end
        tail = <<~LEAN
          def needleItem : ArrayItem := #{item_terms([needle]).first}
          def needleValue (env : Nat → YarvVal) := (needleItem.eval env).getD .nilVal
          def operands : List ArrayItem := #{operands} ++ [needleItem]
        LEAN
        prefix = "compileElements operands"
        suffix = "[#{last},.leave]"
        result = "YarvVal.bool ((itemValues env).any (fun x => x == needleValue env))"
        pushes = "  apply AtPC.arrayOperands operands (#{values} ++ [needleValue env]) _ emittedMatches rfl"
        finish = "  apply AtPC.#{send_op} (itemValues env) (needleValue env) rfl"
      elsif index
        limit = index_limit
        result = "rubyIndex (itemValues env) (indexValue env)"
        tail = <<~LEAN
          def indexExpr : HighExpr := #{index}
          def indexValue (env : Nat → YarvVal) : Int :=
            match evalHighExpr env indexExpr with
            | some (.int i) => i
            | _ => 0
        LEAN
        suffix = "compileHighExpr indexExpr ++ [.opt_aref,.leave]"
        finish = "  apply AtPC.pushItem indexExpr (.int (indexValue env)) rfl (by decide) rfl\n" \
                 "  apply AtPC.arrayIndex (itemValues env) (indexValue env) rfl"
      elsif comparison
        kind = CrubyYarvImporter::ARRAY_TESTS.fetch(method)
        cmp,lhs,rhs = comparison
        sizes = "#{captures || 0} #{names.size}"
        execution = <<~LEAN
          theorem rawComparison_agrees (args : Nat → Int) (item : Int) :
              runRawTest #{sizes} rawBlock args item =
                ArrayCmp.test .#{cmp} #{lhs} #{rhs} (fun i => .int (args i)) (.int item) := by
            exact runRawTest_decode #{sizes} rawBlock .#{kind} .#{cmp} #{lhs} #{rhs} rfl args item
          theorem rawScan_agrees (args : Nat → Int) (xs : List Int) :
              ArrayTest.scan .#{kind}
                (fun v => match v with
                  | .int i => runRawTest #{sizes} rawBlock args i
                  | _ => none) (xs.map YarvVal.int) =
              ArrayTest.scan .#{kind}
                (ArrayCmp.test .#{cmp} #{lhs} #{rhs} (fun i => .int (args i))) (xs.map YarvVal.int) := by
            exact runRawScan_decode #{sizes} rawBlock .#{kind} .#{cmp} #{lhs} #{rhs} rfl args xs
          def integerItems (args : Nat → Int) : List Int :=
            (itemValues (fun i => .int (args i))).filterMap fun v =>
              match v with | .int x => some x | _ => none
          theorem rawProgram_agrees (args : Nat → Int) :
              ∃ b, (ArrayTest.scan .#{kind} (fun v => match v with
                | .int i => runRawTest #{sizes} rawBlock args i
                | _ => none) ((integerItems args).map YarvVal.int)).1 = some b ∧
                (decodeArrayClosure #{sizes} rawBlock).map (fun ops =>
                  evalYarv ops.length ops (fun i => .int (args i))) = some (.returned (.bool b)) := by
            exact rawArrayScan_returns #{sizes} rawBlock .#{kind} .#{cmp} #{lhs} #{rhs}
              sourceItems args (integerItems args) rfl (prog := emitted) rfl emittedMatches rfl
        LEAN
        tail = <<~LEAN
          def compared (env : Nat → YarvVal) :=
            (itemValues env).map (fun x => (ArrayCmp.test .#{cmp} #{lhs} #{rhs} env x).getD .nilVal)
        LEAN
        result = "YarvVal.bool (ArrayTest.eval .#{kind} (compared env))"
        suffix = "[.arrayCompare .#{kind} .#{cmp} #{lhs} #{rhs},.leave]"
        finish = "  apply AtPC.arrayCompare .#{kind} .#{cmp} #{lhs} #{rhs} (itemValues env) (compared env) rfl rfl"
      elsif (kind = CrubyYarvImporter::ARRAY_TESTS[method])
        result = "YarvVal.bool (ArrayTest.eval .#{kind} (itemValues env))"
        suffix = "[.arrayTest .#{kind},.leave]"
        finish = "  apply AtPC.arrayTest .#{kind} (itemValues env) rfl"
      elsif method == :empty?
        result = "YarvVal.bool (itemValues env).isEmpty"
        suffix = "[.opt_empty_p,.leave]"
        finish = "  apply AtPC.arrayEmpty (itemValues env) rfl"
      else
        result = "YarvVal.int (Int.ofNat (itemValues env).length)"
        suffix = "[.opt_length,.leave]"
        finish = "  apply AtPC.arrayLength (itemValues env) rfl"
      end
      checked = if index
        <<~LEAN

          -- The abstract YARV step uses Int. CRuby first converts the index to C long.
          def nativeArrayRun (env : Nat → YarvVal) : YarvOutcome :=
            runNativeIndex #{limit} emitted env
          theorem nativeArrayReturns (args : Nat → Int) :
              let env := fun i => YarvVal.int (args i)
              nativeArrayRun env =
                if indexValue env < -#{limit} ∨ indexValue env ≥ #{limit} then .raised "RangeError"
                else .returned (rubyIndex (itemValues env) (indexValue env)) := by
            intro env
            exact compileNativeIndex_returns #{limit} sourceItems (itemValues env)
              indexExpr (indexValue env) emittedMatches rfl rfl
        LEAN
      end
      decoder = captures ? "decodeArrayClosure #{captures} #{names.size} rawBlock" :
        "rawBlock.mapM (decodeArrayInsn #{names.size})"
      matcher = matcher_proof(index,result,limit) if captures
      (captures ? "" : support) + <<~LEAN

        open Rails.CrubyYarvSemantics
        def sourceItems : List ArrayItem := [#{terms.join(',')}]
        def itemValues (env : Nat → YarvVal) :=
          sourceItems.map (fun e => (ArrayItem.eval env e).getD .nilVal)
        #{tail}
        def emitted : List YarvInstr := [#{ops.join(",")}]
        def rawBlock : List ArrayInsn := [#{raw.join(",")}]
        theorem decodedBlock : #{decoder} = some emitted := by rfl
        theorem emittedMatches : emitted = #{prefix} ++ #{suffix} := by rfl
        #{execution}
        theorem rawArrayReturns (args : Nat → Int) :
            let env := fun i => YarvVal.int (args i)
            #{decoder} = some emitted ∧
            sourceItems.mapM (ArrayItem.eval env) = some (itemValues env) ∧
            evalYarv emitted.length emitted env = .returned (#{result}) := by
          intro env
          refine ⟨decodedBlock,#{literal ? "literalItemsEval sourceItems (itemValues env) rfl" : "rfl"},?_⟩
          suffices run : AtPC emitted env 0 [] (#{result}) from run emitted.length (by omega)
        #{pushes}
        #{finish}
          exact AtPC.leave rfl
        #{checked}
        #{matcher}
      LEAN
    end

    def matcher_proof(index,result,limit)
      source = "some (#{result})"
      run = "evalYarv emitted.length emitted env"
      agreement = "rw [(rawArrayReturns args).2.2]\n  rfl"
      if index
        source = "if indexValue env < -#{limit} ∨ indexValue env ≥ #{limit} then none else #{source}"
        run = "nativeArrayRun env"
        agreement = <<~LEAN.strip
          rw [nativeArrayReturns args]
            by_cases h : indexValue env < -#{limit} ∨ indexValue env ≥ #{limit}
            · rw [if_pos h, if_pos h]; rfl
            · rw [if_neg h, if_neg h]; rfl
        LEAN
      end
      <<~LEAN
        def arraySource (env : Nat → YarvVal) : Option YarvVal := #{source}
        def arrayRun (env : Nat → YarvVal) : YarvOutcome := #{run}
        theorem matchArrayTruth (args : Nat → Int) :
            let env := fun i => YarvVal.int (args i)
            (match arrayRun env with
             | .returned v => some (isTruthy v)
             | _ => none) = (arraySource env).map isTruthy := by
          intro env
          unfold arrayRun arraySource
          #{agreement}
      LEAN
    end
  end
end
