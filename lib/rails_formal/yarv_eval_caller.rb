# frozen_string_literal: true
require_relative "yarv_eval_guards"
require_relative "yarv_eval_write_path"

module RailsFormal
  # Compute the source predicate separately from the compiled prefix.
  # The prefix ends immediately before the receiver of the selected eval.
  class YarvEvalCaller < YarvEvalGuards
    def source_path(node,after)
      throw :unsupported if (@remaining -= 1).negative?
      case node
      when Prism::StatementsNode
        node.body.reverse_each.reduce(after) { |rest,n| source_path(n,rest) }
      when Prism::IfNode, Prism::UnlessNode
        alternate = Prism::IfNode === node ? node.subsequent : node.else_clause
        yes = source_path(node.statements,after)
        no = source_path(alternate,after)
        yes,no = no,yes if Prism::UnlessNode === node
        throw :unsupported if yes.bytesize + no.bytesize > 16384
        "(if (EvalGuard.run #{tree(node.predicate)}).1 then #{yes} else #{no})"
      when Prism::ElseNode, Prism::ParenthesesNode
        source_path(Prism::ElseNode === node ? node.statements : node.body,after)
      when Prism::ReturnNode
        args = node.arguments&.arguments || []
        throw :unsupported if args.size > 1
        args.empty? ? "false" : source_path(args.first,"false")
      when Prism::CallNode
        throw :unsupported unless node.node_id == @call.node_id && node.message_loc.start_offset == @call.message_loc.start_offset
        @found = true
        "true"
      when nil, Prism::IntegerNode, Prism::NilNode, Prism::TrueNode, Prism::FalseNode, Prism::StringNode
        after
      else throw :unsupported
      end
    end

    def verify_caller(dir,index,seq,call,text,selection,state_check:false)
      unknown = {"status"=>"unknown","reason"=>"unsupported_caller"}
      cert = selection["bytecode"]
      return unknown unless cert && cert["status"] == "proved" && seq && seq[9] == :method
      return unknown unless seq[12].empty? && (seq[11].keys - [:lead_num]).empty? && @outer.size == 1
      stack = [Prism.parse(text).value]
      until stack.empty?
        method = stack.pop
        break if Prism::DefNode === method && method.node_id == seq[4][:node_id]
        stack.concat(method.compact_child_nodes)
      end
      return unknown unless Prism::DefNode === method && method.node_id == seq[4][:node_id]
      @call = call
      @types = selection.fetch("inputs").dup
      catch(:unsupported_branch) do
        catch(:unsupported) do
          return unknown unless Prism::StatementsNode === method.body
          statements = method.body.body
          prefix = state_check ? statements.take_while { |n| YarvEvalWritePath.write_block?(n) } : []
          path = statements.drop(prefix.size).reverse_each.reduce("false") { |after,n| source_path(n,after) }
          return unknown unless @found && @atoms.size <= 5
          allowed = seq[11].fetch(:lead_num,0).times.map { |i| "x0_#{i}" }
          if prefix.empty?
            return unknown unless (@types.keys - allowed).empty?
          else
            klass = prefix.all? { |n| YarvEvalState.assignment?(n) } ? YarvEvalState : YarvEvalWritePath
            state = catch(:invalid_scope) { klass.new(seq,prefix,@types) }
            return unknown unless YarvEvalState === state
            seq = state.suffix(seq)
          end
          decoder = YarvEvalBranch.new(@outer,@atoms)
          code = decoder.decode(seq,call,caller_prefix:true)
          header = File.binread(File.join(dir,cert.fetch("file"))).force_encoding("UTF-8")
          return unknown unless Digest::SHA256.hexdigest(header) == cert["sha256"]
          proof = build_caller(index,selection["inputs"].keys.join(" "),path,decoder,code)
          proof << state.proof(index,selection["inputs"].keys) if state
          result = GenAudit.verify(dir,"eval_caller_#{index}.lean",header + "\n" + proof)
          if result["status"] == "proved"
            result["theorem"] = state ? "stateAgreement#{index}" : "callerAgreement#{index}"
          end
          result["writes"] = state.writes if state
          result["conditional_writes"] = true if YarvEvalWritePath === state
          return result.merge("scope"=>"method_entry_to_eval","inputs"=>state ? state.inputs : @types)
        end
      end
      unknown
    rescue KeyError,IndexError,TypeError,SystemStackError
      unknown
    end

    def build_caller(index,args,path,decoder,code)
      params = @types.map { |id,t| "(#{id} : #{t})" }.join(" ")
      inputs = @types.keys.join(" ")
      abstract = path.dup
      bools = @atoms.values.map do |node,term|
        i = node.location.start_offset
        throw :unsupported unless abstract.sub!("(.atom #{i} #{term})","(.atom #{i} b#{i})")
        "b#{i}"
      end
      binders = bools.empty? ? "" : "(#{bools.join(' ')} : Bool)"
      cases = (bools.map { |b| "cases #{b}" } + ["exact ⟨rfl,rfl⟩"]).join(" <;> ")
      values = @atoms.values.map(&:last).join(" ")
      loads = @atoms.values.zip(bools).map do |(node,_),b|
        "  let #{b} ← EvalOperand.run frames [#{decoder.programs.fetch(node.node_id).join(',')}] []"
      end
      <<~LEAN
        def prefixCode #{binders} : List EvalBranch.Op := [#{code.join(',')}]
        def entersEval (code : List EvalBranch.Op) : Bool :=
          match EvalBranch.entry code #{code.size-1} with
          | some ⟨_,[],_⟩ => true
          | _ => false
        theorem prefixAgreement #{binders} :
            let code := prefixCode #{bools.join(' ')}
            entersEval code = #{abstract} ∧
            (EvalBranch.entry code #{code.size-1}).isSome = #{abstract} := by
          #{cases}
        def decodedPrefix #{params} : Option (List EvalBranch.Op) := do
          let frames : EvalOperand.Frames := #{decoder.frame_term(@types)}
        #{loads.join("\n")}
          pure (prefixCode #{bools.join(' ')})
        def reachesEval #{params} := #{path}
        theorem callerReach #{params} :
            (decodedPrefix #{inputs}).map entersEval = some (reachesEval #{inputs}) := by
          exact congrArg some (prefixAgreement #{values}).1
        def callerResult #{params} : EvalBranch.Result := do
          let prefixOps ← decodedPrefix #{inputs}
          if entersEval prefixOps then (decodedCode #{args}).bind EvalBranch.execute else none
        theorem callerAgreement#{index} #{params} :
            callerResult #{inputs} =
              (if reachesEval #{inputs} then some ((evaluatedSite#{index} #{args}).1,(sourceTrace #{args}).2) else none) := by
          have hp : decodedPrefix #{inputs} = some (prefixCode #{values}) := by rfl
          unfold callerResult reachesEval
          rw [hp]
          change (if entersEval (prefixCode #{values}) then
            (decodedCode #{args}).bind EvalBranch.execute else none) = _
          rw [(prefixAgreement #{values}).1,compiledSite#{index}]
      LEAN
    end
  end
end
