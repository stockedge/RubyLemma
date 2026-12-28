# frozen_string_literal: true
require_relative "yarv_eval_branch"

module RailsFormal
  # Relate each rendered string to a result using the lexical slots of the
  # calling frame. All Lean identifiers are generated from numeric indices.
  class YarvEvalGuards
    OPS = { :> => ">", :< => "<", :>= => "≥", :<= => "≤", :== => "=", :!= => "≠" }.freeze

    def initialize(outer,guarded:nil)
      @guarded = guarded
      @outer = outer
      @types = {}
      @trees = []
      @atoms = {}
      @subjects = {}
      @patterns = {}
      @remaining = 256
    end

    def slot(name,type,depth=nil)
      d = @outer.index { |frame| frame.include?(name) }
      throw :unsupported unless d && (!depth || depth == d)
      id = "x#{d}_#{@outer[d].index(name)}"
      throw :unsupported unless (@types[id] ||= type) == type
      id
    end

    def integer(node)
      case node
      when Prism::IntegerNode then "(#{node.value} : Int)"
      when Prism::LocalVariableReadNode then slot(node.name,"Int",node.depth)
      else throw :unsupported
      end
    end

    def arithmetic(node,depth=0)
      throw :unsupported if depth > 48 || (@remaining -= 1).negative?
      case node
      when Prism::ParenthesesNode
        @computed = true
        body = node.body
        throw :unsupported unless Prism::StatementsNode === body && body.body.one?
        arithmetic(body.body.first,depth+1)
      when Prism::CallNode
        @computed = true
        if %i[succ next pred].include?(node.name) && !node.arguments && !node.block && !node.safe_navigation?
          term = arithmetic(node.receiver,depth+1)
          return "(#{term} #{node.name == :pred ? '-' : '+'} 1)"
        end
        if %i[abs magnitude].include?(node.name) && !node.arguments && !node.block && !node.safe_navigation?
          return "(Int.ofNat (Int.natAbs #{arithmetic(node.receiver,depth+1)}))"
        end
        if %i[+@ -@ ~].include?(node.name) && !node.arguments && !node.block && !node.safe_navigation?
          term = arithmetic(node.receiver,depth+1)
          return "(-#{term} - 1)" if node.name == :~
          return node.name == :-@ ? "(-#{term})" : term
        end
        args = node.arguments&.arguments
        if %i[/ % div modulo].include?(node.name)
          throw :unsupported unless !node.block && !node.safe_navigation? && args&.one?
          divisor = args.first
          left = arithmetic(node.receiver,depth+1)
          right = arithmetic(divisor,depth+1)
          if Prism::IntegerNode === divisor
            throw :unsupported if divisor.value.zero?
          else
            throw :unsupported unless @guarded
            @divisors[divisor.node_id] = right
          end
          fn = %i[/ div].include?(node.name) ? "Int.fdiv" : "Int.fmod"
          return "(#{fn} #{left} #{right})"
        end
        throw :unsupported unless [:+,:-,:*].include?(node.name) && !node.block && !node.safe_navigation? && args&.one?
        "(#{arithmetic(node.receiver,depth+1)} #{node.name} #{arithmetic(args.first,depth+1)})"
      else integer(node)
      end
    end

    def atom(node)
      case node
      when Prism::LocalVariableReadNode then slot(node.name,"Bool",node.depth)
      when Prism::TrueNode then "true"
      when Prism::FalseNode then "false"
      when Prism::CallNode
        if %i[zero? negative? positive? even? odd?].include?(node.name)
          throw :unsupported if node.arguments || node.block || node.safe_navigation?
          @computed = true
          term = arithmetic(node.receiver)
          test = {zero?: "= 0",negative?: "< 0",positive?: "> 0",even?: "% 2 = 0",odd?: "% 2 = 1"}
          return "(decide (#{term} #{test.fetch(node.name)}))"
        end
        # Method sends require the full operand decoder even for two plain locals.
        if %i[eql? ===].include?(node.name)
          @computed = true
          op = "="
        else
          op = OPS[node.name]
        end
        args = node.arguments&.arguments
        throw :unsupported unless op && !node.block && !node.safe_navigation? && args&.one?
        "(decide (#{arithmetic(node.receiver)} #{op} #{arithmetic(args.first)}))"
      else throw :unsupported
      end
    end

    attr_reader :atoms, :computed

    def tree(node,depth=0)
      throw :unsupported if depth > 48 || (@remaining -= 1).negative?
      case node
      when Prism::ParenthesesNode
        body = node.body
        throw :unsupported unless Prism::StatementsNode === body && body.body.one?
        return tree(body.body.first,depth+1)
      when Prism::AndNode, Prism::OrNode
        op = Prism::AndNode === node ? "both" : "either"
        return "(.#{op} #{tree(node.left,depth+1)} #{tree(node.right,depth+1)})"
      when Prism::CallNode
        if node.name == :! && !node.arguments && !node.block && !node.safe_navigation?
          return "(.neg #{tree(node.receiver,depth+1)})"
        end
      end
      @divisors = {}
      term = atom(node)
      unless @divisors.empty?
        @guarded[node.node_id] = [@trees.size,@divisors,node.location.start_offset]
      end
      @atoms[node.node_id] = [node,term]
      "(.atom #{node.location.start_offset} #{term})"
    end

    def condition(node)
      @trees << tree(node)
      "(EvalGuard.run (guardTree#{@trees.size-1} INPUTS)).1"
    end

    def matches(subject,pattern)
      unless Prism::RangeNode === pattern
        return "(decide (#{integer(pattern)} = #{subject}))"
      end
      lower = pattern.left ? "(decide (#{integer(pattern.left)} ≤ #{subject}))" : "true"
      upper = "true"
      if pattern.right
        op = pattern.exclude_end? ? "<" : "≤"
        upper = "(decide (#{subject} #{op} #{integer(pattern.right)}))"
      end
      "(#{lower} && #{upper})"
    end

    def guards(node)
      result = {}
      stack = [node.arguments.arguments.first]
      until stack.empty?
        item = stack.pop
        case item
        when Prism::IfNode, Prism::UnlessNode
          predicate = item.predicate
          result[predicate.location.start_offset] = condition(predicate)
        when Prism::CaseNode
          subject = item.predicate && integer(item.predicate)
          @subjects[item.predicate.node_id] = item.predicate if subject
          item.conditions.each do |arm|
            throw :unsupported unless Prism::WhenNode === arm && arm.conditions.size.between?(1,32)
            alternatives = arm.conditions.map do |pattern|
              next tree(pattern) unless subject
              term = matches(subject,pattern)
              @patterns[pattern.node_id] = item.predicate.node_id
              @atoms[pattern.node_id] = [pattern,term]
              "(.atom #{pattern.location.start_offset} #{term})"
            end
            @trees << alternatives.reduce { |a,b| "(.either #{a} #{b})" }
            result[arm.location.start_offset] = "(EvalGuard.run (guardTree#{@trees.size-1} INPUTS)).1"
          end
        end
        stack.concat(item.compact_child_nodes)
      end
      throw :unsupported unless result.size.between?(1,5)
      result
    end

    def verify(dir,index,node,model,equations,seq:nil)
      catch(:unsupported) do
        @guarded = {}
        gates = guards(node)
        equations.each_value do |vars,_,_|
          vars.each { |name,id| throw :unsupported unless slot(name.to_sym,"Int") == id }
        end
        proof = build(index,model,equations,gates)
        cert = GenAudit.verify(dir,"eval_guard_#{index}.lean",proof)
        cert["theorem"] = "selectedSite#{index}" if cert["status"] == "proved"
        if cert["status"] == "proved" && gates.values == @trees.each_index.map { |i| "(EvalGuard.run (guardTree#{i} INPUTS)).1" }
          trees = gates.keys.zip(@trees).to_h
          cert["bytecode"] = YarvEvalBranch.new(@outer,@atoms,@subjects,@patterns,@guarded).verify(dir,index,seq,node,trees,@types,proof)
        end
        return cert.merge("scope"=>"typed_lexical_inputs","inputs"=>@types)
      end
      {"status"=>"unknown","reason"=>"unsupported_guard_or_input"}
    end

    def build(index,model,equations,gates)
      params = @types.map { |id,t| "(#{id} : #{t})" }.join(" ")
      args = @types.keys.join(" ")
      guards = gates.values.map { |term| term.gsub("INPUTS",args) }.join(" ")
      bools = gates.keys.map { |k| "g#{k}" }.join(" ")
      env = gates.keys.map { |k| "if n = #{k} then g#{k} else " }.join + "false"
      dispatch = equations.map do |value,(_,run,_)|
        "if selected = #{YarvEvalCandidates.bytes(value)} then #{run} else "
      end.join + "none"
      choices = model.paths.zip(model.values).map do |path,value|
        test = path.map { |k,b| "(g#{k} = #{b})" }.join(" ∧ ")
        "if #{test} then (#{YarvEvalCandidates.bytes(value)},#{equations.fetch(value.b).last}) else "
      end.join + "([],none)"
      cases = gates.keys.map { |k| "cases g#{k}" }.join(" <;> ")
      proof = GenEvalScope::MODEL.dup.force_encoding("UTF-8") + "\n" + GenAudit.base("EvalCandidates")
      proof << "\n" << GenAudit.base("EvalGuard")
      @trees.each_with_index do |term,i|
        proof << "\ndef guardTree#{i} #{params} : EvalGuard.Guard := #{term}\n"
      end
      @guarded.each_value do |tree,divisors,offset|
        divisors.values.uniq.each_with_index do |divisor,i|
          proof << <<~LEAN
            theorem skippedAtZero#{offset}_#{i} #{params} (h : #{divisor} = 0) :
                (EvalGuard.run (guardTree#{tree} #{args})).2.contains #{offset} = false := by
              simp [guardTree#{tree}, EvalGuard.run, h] <;> repeat' (first | omega | split <;> simp_all)
          LEAN
        end
      end
      proof << "\nopen EvalCandidates\n" << YarvEvalCandidates.proof(index,model)
      proof << <<~LEAN
        def evaluateChoice #{params} (#{bools} : Bool) : Bytes × Option (Int × List EvalScope.Frame) :=
          let selected := render (fun n => #{env}) source#{index}
          let result : Option (Int × List EvalScope.Frame) := #{dispatch}
          (selected,result)
        def evaluatedSite#{index} #{params} := evaluateChoice #{args} #{guards}
        def selectedAgreement #{params} (#{bools} : Bool) : Prop :=
          evaluateChoice #{args} #{bools} = (#{choices})
        theorem allChoices #{params} (#{bools} : Bool) : selectedAgreement #{args} #{bools} := by
          #{cases} <;> rfl
        theorem selectedSite#{index} #{params} : selectedAgreement #{args} #{guards} :=
          allChoices #{args} #{guards}
      LEAN
    end
  end
end
