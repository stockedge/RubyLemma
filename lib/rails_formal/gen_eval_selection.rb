# frozen_string_literal: true

module RailsFormal
  # Join the source-level choice to execution by the byte string it emits.
  # All identifiers below come from the model printers, never from Ruby names.
  class GenEvalSelection
    def self.verify(selection,equations,dir,id)
      row = {"scope"=>"selected_synthetic_integer_block","status"=>"unknown","model_status"=>"unknown"}
      return row.merge("reason"=>"unsupported_selection") unless selection
      proof = catch(:unsupported_join) { new.build(selection,equations) }
      return row.merge(proof) if Hash === proof
      checked = GenAudit.verify(dir,"selected_eval_#{id}.lean",proof)
      status = checked.delete("status")
      row.merge("model_status"=>status,"replay_status"=>selection[:replay_call] ? status : "unknown").merge(checked)
    end

    def build(s,equations)
      hashes = s.fetch(:hashes)
      reject("incomplete_candidates") unless hashes.all? { |h| equations.key?(h) }
      inputs = s.fetch(:inputs)
      params = [s.fetch(:params)]
      args = inputs.values.map(&:last).join(" ")
      bodies = hashes.map do |hash|
        vars,run,expected = equations.fetch(hash)
        rename = {}
        vars.each do |name,slot|
          reject("non_parameter_input") unless s.fetch(:arguments).include?(name.to_sym)
          if (input = inputs[name])
            reject("input_type_conflict") unless input.first == :int
            rename[slot] = input.last
          else
            params << "(#{slot} : Int)"
          end
        end
        [run,expected].map { |term| term.gsub(/\bx\d+_\d+\b/) { |slot| rename.fetch(slot,slot) } }
      end
      paths = s.fetch(:paths)
      bytes = s.fetch(:bytes)
      reject("join_limit") if paths.size > 32 || bytes.sum(&:bytesize) > 16384
      dispatch = bytes.each_with_index.map { |b,i| "if selected = #{b} then #{bodies[i].first} else " }.join + "none"
      goals = []
      arms = paths.each_with_index.map do |(path,index),i|
        unless index
          next "exact False.elim (sourceSelection#{i} #{args} h#{i})"
        end
        goals << "(And #{path} (And (selected = #{bytes[index]}) (result = #{bodies[index].last})))"
        goals.size-1
      end
      reject("incomplete_candidates") if goals.empty?
      goal = goals.reduce { |l,r| "(Or #{l} #{r})" }
      pattern = paths.each_index.map { |i| "h#{i}" }.reduce { |l,r| "(#{l} | #{r})" }
      proof = arms.each_with_index.map do |pos,i|
        steps = if Integer === pos
          ["apply Or.inl"] * (goals.size-1-pos) + (pos.zero? ? [] : ["apply Or.inr"]) +
            ["try dsimp only", "rw [astTranslation #{args}, sourceBytes#{i} #{args} h#{i}]",
             "exact And.intro h#{i} (And.intro rfl rfl)"]
        else
          [pos]
        end
        "  . " + steps.join("\n    ")
      end
      binders = params.uniq.join(" ")
      values = binders.scan(/\((\w+) :/).flatten.join(" ")
      header = s[:replay_proof] ? s[:replay_proof] + "\n" + s.fetch(:suffix) : s.fetch(:proof)
      text = header + "\n" + GenEvalScope::MODEL.delete_prefix("import Std") +
        "\ndef selectedOutcome #{binders} (selected : List UInt8) : Prop :=\n" \
        "  let result := #{dispatch}\n  #{goal}\n" \
        "theorem selectedEval #{binders} : selectedOutcome #{values} (RubyText.run #{s.fetch(:tree)}) := by\n" \
        "  unfold selectedOutcome\n  rcases pathsCover #{args} with #{pattern}\n" + proof.join("\n") + "\n"
      if s[:replay_call]
        text << "theorem selectedEvalReplay #{binders} (hs : List Nat) (p : Prop) (out : List UInt8)\n" \
          "    (h : #{s.fetch(:replay_call)} = some (p,out)) (hp : p) : selectedOutcome #{values} out := by\n" \
          "  rw [replaySound #{args} hs p out h hp]\n  exact selectedEval #{values}\n"
      end
      reject("join_limit") if text.bytesize > 524288
      text
    end

    private

    def reject(reason)
      throw :unsupported_join,{"reason"=>reason}
    end
  end
end
