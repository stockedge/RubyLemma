# frozen_string_literal: true
require_relative "yarv_matcher_bridge"

module RailsFormal
  module YarvGeneralization
    module_function

    def candidate_defs(info,ast,scope,outcomes)
      root = YarvSourceBridge.sole_expression(ast.value.statements)
      if info["array_matcher"] && Prism::CallNode === root &&
          Prism::ArrayNode === YarvSourceBridge.sole_expression(root.receiver)
        items,index = YarvArrayExpression.translate(root,scope)
        raise ArgumentError unless index
        terms = YarvArrayExpression.item_terms(items)
        limit = YarvArrayExpression.index_limit
        return true, <<~LEAN
          def candidate : List ArrayItem := [#{terms.join(',')}]
          def candidateIndex : HighExpr := #{index}
          def prediction (args : Nat -> Int) : Option Bool :=
            let env := inputEnv args
            match candidate.mapM (ArrayItem.eval env), evalHighExpr env candidateIndex with
            | some values, some (.int i) =>
              (if i < -#{limit} ∨ i ≥ #{limit} then none else some (rubyIndex values i)).map isTruthy
            | _, _ => none
        LEAN
      end
      expression = YarvSourceBridge.value_expr(ast.value.statements,scope,boolean:true,outcomes:outcomes)
      return false, <<~LEAN
        def candidate : ProcValue := #{YarvSourceBridge.value_term(expression)}
        def prediction (args : Nat -> Int) := (candidate.eval (inputEnv args)).map isTruthy
      LEAN
    end

    # Candidate text is untrusted. Only the restricted AST is translated to Lean.
    def law(info,text)
      raise ArgumentError unless String === text
      params = info.fetch("params").map(&:to_sym)
      ast = Prism.parse(text,scopes:[params])
      raise ArgumentError unless ast.success?
      scope = params.each_with_index.to_h { |name,i| [name,[i,:int]] }
      outcomes = YarvMatcherBridge.outcome_mode?(info)
      indexed_candidate,candidate = candidate_defs(info,ast,scope,outcomes)
      index_defs = "indexValue,indexExpr," if info["array_index"]
      index_defs = "ArrayTest.eval,List.any,List.all,List.countP_cons," if info["array_test"]
      index_defs = "needleValue,needleItem,List.any,BEq.beq,yarvValBeq," if info["array_include"]
      index_defs = "compared,ArrayCmp.test,ArrayBound.read,ArrayCmp.apply,#{index_defs}" if info["instructions"]&.any? { |i| i["op"] == "arrayCompare" }
      index_defs = "#{index_defs}candidateIndex," if indexed_candidate
      ns = info.fetch("namespace")
      env = "fun i => YarvVal.int (args i)"
      env = "fun i => if i < #{params.length} then YarvVal.int (args i) else YarvVal.nilVal" if outcomes || info["local_slots"] > 1
      eager = info.key?("constructor_divisors")
      source = eager ? "classSource args" : "sourceTree.denote (inputEnv args)"
      vm = eager ? "classRun args" : "evalYarv emitted.length emitted (inputEnv args)"
      if info["array_matcher"]
        source = "arraySource (inputEnv args)"
        vm = "arrayRun (inputEnv args)"
      end
      run_proof = if eager
                    "have run := classAgreement args"
                  else
                    <<~LEAN
                      have run := (rawBranchOutcome args).2
                      rw [← ProcPlan.expand_denote] at run
                      change #{vm} = arithmeticResult (#{source}) at run
                    LEAN
                  end
      execution = if info["array_matcher"]
                    "exact And.intro src ((matchArrayTruth args).trans src)"
                  elsif outcomes
                    <<~LEAN
                      #{run_proof.strip}
                      refine And.intro src ?_
                      rw [run]
                      cases value : #{source} <;>
                        simp [value,arithmeticResult] at src ⊢ <;> exact src
                    LEAN
                  else
                    <<~LEAN
                      obtain \u27e8v, run, truth\u27e9 := matchBlockTruth args
                      change evalYarv emitted.length emitted (inputEnv args) = .returned v at run
                      refine And.intro src ?_
                      rw [run]
                      exact truth.symm.trans src
                    LEAN
                  end
      outcome_law = <<~LEAN if outcomes
        theorem exceptionConsequence (h : Law) (args : Nat → Int)
            (predicted : prediction args = none) :
            (#{source}).map isTruthy = none ∧ (#{vm}) = .raised "ZeroDivisionError" := by
          have src := (h args).trans predicted
          #{run_proof.strip.gsub("\n","\n  ")}
          refine And.intro src ?_
          rw [run]
          cases value : #{source} with
          | none => rfl
          | some v => simp [value] at src

        theorem verifiedOutcome (args : Nat → Int) :
            matcherResult (#{vm}) =
              some (match prediction args with
                    | some b => Except.ok b
                    | none => Except.error "ZeroDivisionError") := by
          #{run_proof.strip.gsub("\n","\n  ")}
          rw [run, matcherResult_eq, ← verified args]
          cases #{source} <;> rfl
      LEAN
      if info["array_index"]
        outcome_law = <<~LEAN
          theorem exceptionConsequence (h : Law) (args : Nat → Int)
              (predicted : prediction args = none) :
              (arraySource (inputEnv args)).map isTruthy = none ∧
              arrayRun (inputEnv args) = .raised "RangeError" := by
            have src := (h args).trans predicted
            refine ⟨src, ?_⟩
            unfold arrayRun inputEnv
            rw [nativeArrayReturns args]
            unfold arraySource inputEnv at src
            split
            · rfl
            · rename_i hin
              rw [if_neg hin] at src
              contradiction
        LEAN
      end
      <<~LEAN
        namespace #{ns}
        def inputEnv (args : Nat -> Int) : Nat -> YarvVal := #{env}
        #{candidate}
        def Law : Prop := \u2200 args, (#{source}).map isTruthy = prediction args
        theorem verified : Law := by
          intro args
          first
          | rfl
          | have boolTruth (v : Bool) : isTruthy (.bool v) = v := by cases v <;> rfl
            simp [#{eager ? "classSource,sourceFields,constructorAgreement,FieldExpr.value,methodEnv," : ""}boolTruth,#{index_defs}#{info["array_matcher"] ? "arraySource,itemValues,sourceItems,ArrayItem.eval,rubyIndex" : "sourceTree,sourcePlan"},ProcPlan.expand,ProcTree.denote,ProcValue.eval,
              inputEnv,evalHighExpr,prediction,candidate,updateLocal] <;>
              first
              | omega
              | split <;> rfl
              #{info["array_include"] || info["array_test"] ? "| ((repeat' split) <;> simp [boolTruth, *] <;> try omega) <;> done" : ""}
              #{info["array_test"] == "oneTrue" ? "| ((repeat' split) <;> simp_all [boolTruth] <;> grind) <;> done" : ""}
              | (split <;> simp_all [BEq.beq,yarvValBeq] <;> try (split <;> simp_all [BEq.beq,yarvValBeq])) <;> done
              | simp [Int.sub_eq_add_neg,Int.neg_add,Int.neg_neg,Int.add_assoc,Int.add_comm,Int.add_left_comm]
        theorem consequence (h : Law) (args : Nat -> Int) (b : Bool)
            (predicted : prediction args = some b) :
            (#{source}).map isTruthy = some b /\\
            (match #{vm} with
             | .returned v => some (isTruthy v)
             | _ => none) = some b := by
          have src := (h args).trans predicted
          #{execution.strip.gsub("\n","\n  ")}
        #{outcome_law}
        end #{ns}
      LEAN
    end

    def conjunction(terms)
      terms.reverse_each.reduce(nil) { |tail,head| tail ? "(And.intro #{head} #{tail})" : head }
    end

    def laws(definitions,candidates)
      raise ArgumentError unless !definitions.empty? && Hash === candidates && definitions.keys.sort == candidates.keys.sort
      definitions.map { |name,info| law(info,candidates.fetch(name)) }.join("\n")
    end

    def decode_term(info,row)
      term = "#{info.fetch('namespace')}.#{info['method'] ? 'decodedMethod' : 'decodedBlock'}"
      term = "(And.intro rfl #{term})" if info["trace"]
      row["input_namespace"] ? "(And.intro #{row['input_namespace']}.checked #{term})" : term
    end

    def generate(definitions,rows,goals)
      ns = definitions.values.map { |info| info.fetch("namespace") }
      proof = +"def JointLaws : Prop := #{ns.map { |n| "#{n}.Law" }.join(" /\\ ")}\n"
      proof << "theorem verifiedLaws : JointLaws := #{conjunction(ns.map { |n| "#{n}.verified" })}\n"
      cases = rows.each_with_index.map do |row,i|
        next "case#{i}" if row["direct_expression"]
        name = row.fetch("definition")
        pos = ns.index(name)
        h = "laws" + ".2" * pos + (pos == ns.size-1 ? "" : ".1")
        if row["constructor_only"]
          next definitions.fetch(row.fetch("predicate_key"))["trace"] ? "case#{i}" : "(case#{i} #{h})"
        end
        consequence = if row["expected_exception"]
                        "#{name}.exceptionConsequence #{h} inputs#{i} rfl"
                      else
                        "#{name}.consequence #{h} inputs#{i} #{row.fetch('expected_truth')} rfl"
                      end
        "(And.intro #{decode_term(definitions.fetch(row.fetch("predicate_key")),row)} (#{consequence}))"
      end
      proof << "theorem generalizes (laws : JointLaws) : #{goals} :=\n  #{conjunction(cases)}\n"
      proof << "theorem allExpectations : #{goals} := generalizes verifiedLaws\n"
    end
  end
end
