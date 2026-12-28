# frozen_string_literal: true
require_relative "yarv_eval_candidates"
require_relative "gen_audit"
require_relative "yarv_eval_caller"

module RailsFormal
  module YarvEvalSemantics
    module_function

    def direct_binding?(node)
      Prism::CallNode === node && node.name == :binding && !node.receiver && !node.arguments && !node.block
    end

    def scopes(text,sequences={})
      frames = {}
      pending = [RubyVM::InstructionSequence.compile(text)]
      until pending.empty?
        seq = pending.pop
        a = seq.to_a
        a[4][:node_ids].uniq.each do |n|
          sequences[n] = sequences.key?(n) ? nil : a if n && n >= 0
        end
        id = a[4][:node_id]
        frames[id] = frames.key?(id) ? nil : [a[9],a[10]]
        seq.each_child { |child| pending << child }
      end
      sites = {}
      stack = [[Prism.parse(text).value,[]]]
      until stack.empty?
        node,outer = stack.pop
        kind = case node
               when Prism::ProgramNode then :top
               when Prism::DefNode then :method
               when Prism::BlockNode, Prism::LambdaNode then :block
               when Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode then :class
               when Prism::RescueNode, Prism::EnsureNode, Prism::ForNode then next
               end
        if kind
          next unless frames[node.node_id] == [kind,node.locals] && node.locals.all?(Symbol)
          body = kind == :top ? node.statements : node.body
          stack << [body,[node.locals] + (kind == :block ? outer : [])] if body
          next
        end
        if Prism::CallNode === node && node.name == :eval && !node.block
          args = node.arguments&.arguments || []
          if (!node.receiver && (args.size == 1 || (args.size == 2 && direct_binding?(args.last)))) ||
              (direct_binding?(node.receiver) && args.size == 1)
            sites[[node.node_id,node.message_loc.start_offset]] = [outer,!!node.receiver || args.size == 2]
          end
        end
        node.compact_child_nodes.each { |child| stack << [child,outer] }
      end
      sites
    rescue SyntaxError,ArgumentError,EncodingError,SystemStackError
      {}
    end

    def joint(index,model,equations)
      lean = GenEvalScope::MODEL.dup.force_encoding("UTF-8") + "\n" + GenAudit.base("EvalCandidates")
      lean << "\nopen EvalCandidates\n" << YarvEvalCandidates.proof(index,model)
      entries = equations.each_with_index.to_h do |(value,(vars,run,expected)),i|
        params = vars.values.map { |v| "(#{v} : Int)" }.join(" ")
        quantifier = params.empty? ? "" : "∀ #{params}, "
        lean << "def agreement#{i} : Prop := #{quantifier}#{run} = #{expected}\n"
        lean << "theorem translated#{i} : agreement#{i} := by unfold agreement#{i}; intros; rfl\n"
        [value,["⟨#{YarvEvalCandidates.bytes(value)},agreement#{i}⟩","translated#{i}"]]
      end
      items,proofs = model.values.map { |v| entries.fetch(v.b) }.transpose
      lean << <<~LEAN
        def obligations : List Obligation := [#{items.join(',')}]
        theorem aligned : obligations.map Obligation.source = enumerate source#{index} := by rfl
        theorem allValid : valid obligations := by
          simp only [obligations,valid]
          exact ⟨#{proofs.join(',')},trivial⟩
        theorem preservesSite#{index} (env : Nat → Bool) :
            ∃ c ∈ obligations, c.source = render env source#{index} ∧ c.agreement :=
          selectValid source#{index} obligations aligned allValid env
      LEAN
    end

    def analyze(root:,dir:,selection:false,bytecode:false,caller_check:false,state_check:false)
      caller_check ||= state_check
      layouts = {}
      sequences = Hash.new { |h,k| h[k] = {} }
      tasks = []
      files = YarvLocks.sources(root)
      coverage = YarvEvalCandidates.analyze(root:root,dir:dir,files:files) do |row,node,model,text|
        sites = files.key?(row["path"]) ? (layouts[row["path"]] ||= scopes(text,sequences[row["path"]])) : {}
        tasks << [row,model,node,sites[[node.node_id,row["offset"]]],text]
      end
      cache = {}
      tasks.each_with_index do |(row,model,node,layout,text),i|
        next unless row["model_status"] == "proved"
        row["translation"] = {"status"=>"unknown","reason"=>"unsupported_scope"}
        next unless layout
        outer,explicit = layout
        equations = {}
        model.values.map(&:b).uniq.zip(row["candidates"]).each do |value,candidate|
          compiler = GenEvalStatic.new
          cert = catch(:invalid_scope) do
            compiler.compile_candidate(outer,value.dup.force_encoding("UTF-8"),explicit,dir,cache)
          end
          candidate["translation"] = {"status"=>"unknown"}.merge(cert)
          equations[value] = compiler.equation if cert["status"] == "proved"
        end
        if equations.size != row["candidates"].size
          blocked = row["candidates"].any? { |c| c.dig("translation","status") == "blocked" }
          row["translation"] = {"status"=>blocked ? "blocked" : "unknown","reason"=>"incomplete_translation"}
          next
        end
        cert = GenAudit.verify(dir,"eval_site_#{i}.lean",joint(i,model,equations))
        cert["theorem"] = "preservesSite#{i}" if cert["status"] == "proved"
        row["translation"] = cert
        if cert["status"] == "proved" && model.values.size > 1
          seq = sequences[row["path"]][node.node_id]
          row["selection"] = YarvEvalGuards.new(outer).verify(dir,i,node,model,equations,seq:seq)
          if caller_check
            row["caller"] = YarvEvalCaller.new(outer).verify_caller(dir,i,seq,node,text,row["selection"],state_check:state_check)
          end
        end
      end
      raise ArgumentError,"source changed" unless files == YarvLocks.sources(root)
      statuses = [coverage["status"]] + coverage["sites"].map { |r| r.dig("translation","status") }
      if selection || bytecode || caller_check
        tasks.each do |row,model,_,_|
          statuses << row.dig("selection","status") if model.values.size > 1
          statuses << row.dig("selection","bytecode","status") if bytecode || caller_check
          statuses << row.dig("caller","status") if caller_check
        end
      end
      status = statuses.include?("blocked") ? "blocked" : "unknown"
      status = "proved" if tasks.any? && statuses.uniq == ["proved"]
      scope = selection ? "finite_eval_guard_selection" : "finite_eval_integer_translation"
      scope = "normalized_eval_argument" if bytecode
      scope = "method_entry_to_eval" if caller_check
      {"scope"=>scope,"status"=>status,"project_proof"=>"unknown","coverage"=>coverage}
    end
  end
end
