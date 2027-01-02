# frozen_string_literal: true
require "optparse"
require "fileutils"
require "timeout"
require "open3"
require_relative "gen_trim_generalization"
require_relative "gen_trim_decode"
require_relative "gen_source_audit"
require_relative "gen_transaction_proof"
require_relative "gen_parametric_transaction"
require_relative "gen_transaction_run_laws"
require_relative "gen_law_groups"
require_relative "gen_law_basis"
require_relative "gen_transaction_agreement"
require_relative "gen_sqlite_integer"
require_relative "gen_integer_guard"
require_relative "gen_guarded_laws"
require_relative "gen_transaction_proposal"
require_relative "gen_schedule"
require_relative "gen_runtime"
require_relative "gen_eval_binding"
require_relative "gen_guard_runtime"
require_relative "gen_eval_scope"
require_relative "gen_eval_static"
require_relative "gen_eval_observation"
require_relative "gen_eval_selection"
require_relative "gen_trim_observation"
require_relative "gen_trim_caller"
require_relative "gen_substitution"
require_relative "gen_matcher_binding"
require_relative "gen_predicate_bridge"
require_relative "gen_magnitude_predicate"
require_relative "gen_decision_predicate"
require_relative "gen_auto_matcher"

module RailsFormal
  module GenAudit
    module_function

    def verify(dir, filename, text, env: {}, chdir: nil)
      File.binwrite(File.join(dir,filename), text)
      out, err, status, timeout = Gen05.run_lean(text, env: env, chdir: chdir)
      result = {"file"=>filename,"sha256"=>Digest::SHA256.hexdigest(text)}
      return result.merge("status"=>"blocked") unless status
      result["status"] = status.success? && !timeout && !out.include?("declaration uses 'sorry'") ? "proved" : "unknown"
      result["diagnostic"] = (out + err)[0,1500] unless result["status"] == "proved"
      result
    end

    def base(name)
      File.read(File.expand_path("../../Rails/#{name}.lean", __dir__), encoding:"UTF-8")
    end

    # Keep adjacent bodies of one matcher in the same Lean translation.
    def translation_chunks(scan, batch)
      chunks = []
      start = 0

      while start < batch.size
        stop = [start + 32, batch.size].min

        if stop < batch.size
          left, right = batch[stop - 1].first, batch[stop].first
          if left["kind"] == "matcher_block" && right["kind"] == "matcher_block"
            node = scan.matcher_nodes[left["proof_index"]]
            stop -= 1 if node && node.equal?(scan.matcher_nodes[right["proof_index"]])
          end
        end

        chunks << batch[start...stop]
        start = stop
      end

      chunks
    end

    def source_proof(scan, dir, runtime = nil)
      scan.proofs.each do |entry,|
        next unless entry["kind"] == "matcher_block"
        entry["static_predicate_check"] = "unknown"
        entry.delete("static_predicate")
        entry.delete("static_predicate_certificate")
        entry["complement_check"] = "unknown"
        entry.delete("complement_certificate")
        entry.delete("complement_counterexample")
        entry["decision_check"] = "unknown"
        entry.delete("decision_predicate")
        entry.delete("decision_certificate")
        entry["magnitude_check"] = "unknown"
        entry.delete("magnitude_predicate")
        entry.delete("magnitude_certificate")
      end
      observations = runtime ? GenMatcherBinding.bind(scan,runtime) : {}
      return {"status"=>"unknown","reason"=>"no supported method"} if scan.proofs.empty?
      results = []
      # A failed progress obligation must not invalidate unrelated translations.
      separate = ->(row) { row[1].first == "loop" && row[1][5].last.last[2].first != "lit" }
      batches = scan.proofs.slice_when { |a,b| separate.call(a) || separate.call(b) }
      batches.flat_map { |batch| translation_chunks(scan, batch) }.each_with_index do |chunk,index|
        lines = [base("GenRuby"), base("GenBranch").delete_prefix("import Rails.GenRuby")]
        lines << base("GenLocals").delete_prefix("import Rails.GenRuby") if chunk.any? { |row,t,| %w[locals loop].include?(t.first) || scan.direct_inputs.key?(row["proof_index"]) }
        lines << base("GenLoop").delete_prefix("import Rails.GenLocals") if chunk.any? { |_,t,| t.first == "loop" }
        lines << base("GenText").delete_prefix("import Rails.GenBranch") if chunk.any? { |_,t,| t.first == "text" }
        lines << base("GenHash").delete_prefix("import Std") if chunk.any? { |_,t,| t.first == "hash" }
        lines << base("GenArray").delete_prefix("import Std") if chunk.any? { |_,t,| t.first == "array" }
        chunk.each do |entry, tree, code|
          i = entry.fetch("proof_index")
          if tree.first == "loop"
            lines << GenLoop.proof(i,tree,code)
            next
          end
          if tree.first == "locals"
            lines << GenLocals.proof(i,tree,code)
            next
          end
          params = (1...Integer(entry["arity"])).map { |j| "x#{j}" }
          binder = params.empty? ? "" : " (#{params.join(' ')} : Int)"
          args = params.empty? ? "" : " " + params.join(" ")
          source = "(source#{i}#{args})"
          target = "(bytecode#{i}#{args})"
          if tree.first == "hash"
            lines << "def source#{i}#{binder} : GenHash.Source := #{GenHash.render(tree.drop(1),false)}"
            lines << "def bytecode#{i}#{binder} : List GenHash.Op := #{GenHash.render(code,true)}"
            lines << "theorem translation#{i} (xs : GenHash.Entries)#{binder} :"
            lines << "    GenHash.run xs #{target} = some (GenHash.denote xs #{source}) := by"
            lines << "  have h : #{target} = GenHash.lower #{source} := by rfl"
            lines << "  rw [h, GenHash.preserves]"
            lines << "theorem indifferentTranslation#{i} (xs : GenHash.Entries)#{binder} :"
            lines << "    GenHash.run xs (#{target}.map GenHash.convertOp) = some (GenHash.denote xs (GenHash.indifferent #{source})) := by"
            lines << "  have h : #{target} = GenHash.lower #{source} := by rfl"
            lines << "  rw [h, GenHash.indifferent_preserves]"
            next
          end
          if tree.first == "array"
            lines << "def source#{i}#{binder} : GenArray.Source := #{GenArray.render(tree.drop(1),false)}"
            lines << "def bytecode#{i}#{binder} : List GenArray.Op := #{GenArray.render(code,true)}"
            lines << "theorem translation#{i} (xs : GenArray.Values)#{binder} :"
            lines << "    GenArray.run xs #{target} = GenArray.denote xs #{source} := by"
            lines << "  have h : #{target} = GenArray.lower #{source} := by rfl"
            lines << "  rw [h, GenArray.preserves]"
            next
          end
          if tree.first == "text" && tree[1] == "value"
            lines << "def source#{i}#{binder} : GenText.ValueTest := #{GenText.render(tree.drop(1),false)}"
            lines << "def bytecode#{i}#{binder} : List GenText.ValueOp := #{GenText.render(code,true)}"
            lines << "theorem translation#{i} (x : String)#{binder} :"
            lines << "    GenText.valueRun x #{target} [] = some (GenText.valueDenote x #{source}) := by"
            lines << "  have h : #{target} = GenText.valueLower #{source} := by rfl"
            lines << "  rw [h, GenText.value_preserves]"
            next
          end
          if tree.first == "text"
            lines << "def source#{i}#{binder} : GenText.Source := #{GenText.render(tree.drop(1),false)}"
            lines << "def bytecode#{i}#{binder} : List GenText.Op := #{GenText.render(code,true)}"
            lines << "theorem translation#{i} (x : String)#{binder} :"
            lines << "    GenText.run (GenText.measure x) #{target} = some (GenText.denote (GenText.measure x) #{source}) := by"
            lines << "  have h : #{target} = GenText.lower #{source} := by rfl"
            lines << "  rw [h, GenText.string_preserves]"
            if entry["scope"] == "string_or_array_cardinality"
              lines << "theorem arrayTranslation#{i} {A : Type} (xs : List A)#{binder} :"
              lines << "    GenText.run (GenText.Metrics.mk xs.length 0) #{target} = GenText.cardinality xs.length #{source} := by"
              lines << "  have h : #{target} = GenText.lower #{source} := by rfl"
              lines << "  rw [h]; exact GenText.array_preserves xs #{source} rfl"
            end
            next
          end
          direct = scan.direct_inputs[i]
          if %w[interval ite not boolean symbol].include?(tree.first)
            lines << "def source#{i}#{binder} : GenBranch.Source := #{GenBranch.render_source(tree)}"
            lines << "def bytecode#{i}#{binder} : GenBranch.Code := #{GenBranch.render_code(code)}"
            lines << "theorem translation#{i} (x : Int)#{binder} :"
            lines << "    GenBranch.execute x #{target} = some (GenBranch.denote x #{source}) := by"
            lines << "  have h : #{target} = GenBranch.lower #{source} := by rfl"
            lines << "  rw [h, GenBranch.preserves]"
            lines << GenLocals.direct_proof(i,tree,direct,params) if direct
            next
          end
          lines << "def source#{i}#{binder} : GenRuby.Expr := #{GenJoint.expression(tree)}"
          lines << "def bytecode#{i}#{binder} : List GenRuby.Op := #{GenJoint.instructions(code)}"
          lines << "theorem translation#{i} (x : Int)#{binder} :"
          lines << "    GenRuby.run x #{target} [] = some [GenRuby.compile #{source} x] := by"
          lines << "  have h : #{target} = GenRuby.emit true #{source} [] := by rfl"
          lines << "  rw [h, GenRuby.bytecode_correct]"
          lines << GenLocals.direct_proof(i,tree,direct,params) if direct
        end
        proof = verify(dir, "translation#{index}.lean", lines.join("\n")+"\n")
        chunk.each { |entry,| entry.merge!("status"=>proof["status"],"certificate"=>proof["file"]) }
        results << proof
        next unless proof["status"] == "proved"
        results.concat(GenPredicateBridge.audit_static(scan, chunk, observations, lines, dir, index))
        results.concat(GenMagnitudePredicate.audit(chunk, lines, dir))
        results.concat(GenDecisionPredicate.audit(chunk, lines, dir))
        checks = chunk.flat_map do |entry,tree,_|
          i = entry.fetch("proof_index")
          observations.fetch(i,[]).each_with_index.map do |event,j|
            [event,GenMatcherBinding.theorem(i,j,tree,event)]
          end
        end
        unless checks.empty?
          instance = verify(dir,"instances#{index}.lean",(lines + checks.map(&:last)).join("\n")+"\n")
          checks.each do |event,_|
            event["instance_check"] = instance["status"]
            event["instance_certificate"] = instance["file"]
          end
          results << instance
          results.concat(GenPredicateBridge.audit(scan, checks, lines, dir, index)) if instance["status"] == "proved"
          results.concat(GenPredicateBridge.audit_universal(scan, checks, lines, dir, index)) if instance["status"] == "proved"
        end
        results.concat(GenDecisionPredicate.audit_pairs(scan, chunk, lines, dir, observations))
      end
      {"scope"=>scan.proofs.any? { |_,t,| %w[text array].include?(t.first) } ? "paired_typed_methods" : "paired_integer_methods","certificates"=>results}
    end

    def schedule(spec, dir, limit, runtime = nil, wait_catalog: false)
      model = GenSchedule.new(spec, limit: limit)
      result = model.explore.merge("model_sha256"=>Digest::SHA256.hexdigest(JSON.generate(spec)))
      if wait_catalog
        snapshots = []
        controls = []
        catalog = model.wait_catalog(snapshots:snapshots,controls:controls) do |row,index|
          cycle = row.fetch("wait_cycle")
          sql = (cycle + row.fetch("wait_dependents",[])).any? { |e| e["kind"] == "transaction" } ||
            row["trace"].any? { |_,cmd| GenTraceWitness::TX_OPS.key?(cmd.first) || cmd.first == "db_add" }
          row["replay"] = sql ? model.sqlite_replay(row) : model.replay(row)
          witness = model.trace_lean(row,transactions:sql)
          row["trace_certificate"] = witness ? verify(dir,"catalog_trace_#{index}.lean",witness) :
            {"status"=>"unknown","reason"=>"unsupported_trace"}
          row["cycle_certificate"] = cycle.size <= 128 ?
            verify(dir,"catalog_cycle_#{index}.lean",model.cycle_lean(cycle)) :
            {"status"=>"unknown","reason"=>"wait_graph_limit"}
        end
        catalog["coverage_certificate"] = if catalog["search"] == "exhausted" && snapshots.size == catalog["states"]
          code,metadata = model.wait_coverage(snapshots,catalog.fetch("cycles"))
          verify(dir,"wait_coverage.lean",code).merge(metadata)
        else
          {"status"=>"unknown","reason"=>catalog["reason"] || "incomplete_snapshots"}
        end
        coverage = catalog.fetch("coverage_certificate")
        catalog["reachability_certificate"] = if coverage["status"] != "proved"
          {"status"=>"unknown","reason"=>"incomplete_coverage"}
        elsif (control = model.wait_control(controls,metadata.fetch("resources")))
          verify(dir,"wait_reachability.lean",code + "\n" + control.first).merge(control.last)
        else
          {"status"=>"unknown","reason"=>"unsupported_control"}
        end
        result["wait_catalog"] = catalog
      end
      if spec.fetch("jobs",[]).any? && %w[checked refuted].include?(result["status"])
        result["delivery_witness"] = model.delivery_witness(result,dir)
      end
      if result["status"] == "refuted" && (result["wait_cycle"] || %w[stale_write final_state worker_exception].include?(result["reason"]))
        result["replay"] = model.replay(result)
        witness = model.trace_lean(result)
        result["trace_certificate"] = if witness
          verify(dir,"trace_witness.lean",witness)
        else
          {"status"=>"unknown","reason"=>"unsupported_trace"}
        end
        cycle = result["wait_cycle"]
        if (groups = result["wait_components"])
          result["components_certificate"] = if groups.sum { |g| g["cycle"].size + g["dependents"].size } > 128
            {"status"=>"unknown","reason"=>"wait_graph_limit"}
          elsif groups.any? { |g| g["cycle"].size < 2 }
            {"status"=>"unknown","reason"=>"self_wait"}
          else
            verify(dir,"wait_components.lean",model.components_lean(groups))
          end
        end
        if (extra = result["wait_dependents"])
          result["dependent_certificate"] = if cycle.size + extra.size <= 128
            verify(dir,"wait_dependents.lean",model.dependents_lean(cycle,extra))
          else
            {"status"=>"unknown","reason"=>"wait_graph_limit"}
          end
        end
        if cycle && cycle.size <= 128
          result["cycle_certificate"] = verify(dir,"wait_cycle.lean",model.cycle_lean(cycle))
        end
      end
      if result["reason"] == "committed_invariant" ||
         (result["reason"] == "worker_exception" && spec.fetch("threads").flatten(1).any? { |cmd| GenThreadFault::DB_OPS.include?(cmd.first) }) ||
         (Array(result["wait_cycle"]) + Array(result["wait_dependents"])).any? { |e| e["kind"] == "transaction" } ||
         Array(result["wait_components"]).any? { |g| (g["cycle"] + g["dependents"]).any? { |e| e["kind"] == "transaction" } }
        result["sqlite_replay"] = model.sqlite_replay(result)
        witness = model.trace_lean(result,transactions:true)
        result["transaction_certificate"] = witness ? verify(dir,"transaction_witness.lean",witness) :
          {"status"=>"unknown","reason"=>"unsupported_trace"}
      end
      return result unless result["status"] == "checked"
      return result.merge("certificate"=>{"status"=>"unknown","reason"=>"certificate_size"}) if model.graph.size > 256
      result["projection"] = model.project_jobs(runtime) if spec.key?("job_classes") || spec.key?("db_operations")
      nodes = model.graph.map do |rank,edges,sums,jobs,final,res|
        tuples = [sums,jobs,final].map { |arr| "[" + arr.map { |a,b| "(#{a}, #{b})" }.join(", ") + "]" }
        "  ⟨#{rank}, #{edges}, #{tuples.join(', ')}, #{res}⟩"
      end
      lean = base("GenSchedule") + <<~LEAN

        open GenSchedule
        set_option maxRecDepth 8192
        set_option maxHeartbeats 4000000
        def graph : List Node := [
        #{nodes.join(",\n")}]
        theorem checked : check graph = true := by decide +kernel
        def cert := certificate graph checked
        theorem safety (i : Nat) (h : Reachable (edges graph) 0 i) :
            (node graph i).safe = true := cert.reachable_safe i h
        theorem progress (i : Nat) (h : Reachable (edges graph) 0 i)
            (stop : Terminal (edges graph) i) : (node graph i).rank = 0 :=
          no_deadlock graph checked i h stop
        theorem termination (f : Nat → Nat) (h : Cert.Run (edges graph) 0 f) : False :=
          cert.no_infinite_run h
      LEAN
      lean += model.projection_lean(result["projection"])
      result.merge("certificate"=>verify(dir,"schedule.lean",lean))
    rescue ArgumentError, KeyError, TypeError => e
      {"status"=>"unknown","reason"=>e.message}
    end

    def summarize_events(doc)
      events = doc.fetch("events")
      jobs = events.select { |e| e["job_digest"] }.group_by { |e| e.fetch("job_digest") }
      doc["deliveries"] = jobs.map do |key,records|
        completed = records.select { |e| e["event"] == "perform.active_job" }
        {"id"=>key, "enqueues"=>records.count { |e| e["event"] == "enqueue.active_job" },
         "starts"=>records.count { |e| e["event"] == "perform_start.active_job" },
         "finishes"=>completed.size, "exceptions"=>completed.count { |e| e["exception"] },
         "guarantee"=>"unknown"}
      end
      doc["transactions"] = events.select { |e| e["event"] == "transaction.active_record" }
                                   .map { |e| e["outcome"] || "unknown" }.tally
      doc["dynamic_opcodes"] = events.filter_map { |e| e["opcodes"] }.each_with_object(Hash.new(0)) do |counts,total|
        counts.each { |key,n| total[key] += n }
      end
    end

    # Partition only the extracted Boolean and integer conditions. This says nothing about
    # whether the program reaches the site or dispatches to Kernel#eval.
    # Split the most frequent remaining atom. Lean still checks the full
    # sum of the original guards at every leaf, including uncovered cases.
    def guard_cases(guards,keys,vars,budget = [127],indent = "  ")
      return if (budget[0] -= 1).negative?
      atom = guards.flat_map(&:keys).tally.max_by { |_,count| count }&.first
      return "#{indent}simp_all <;> omega" if !atom && keys.any? { |k| k.include?(" < ") }
      return "#{indent}simp" unless atom
      i = keys.index(atom)
      lines = ["#{indent}cases #{atom.include?(" < ") ? "h#{i} : " : ""}#{vars.fetch(i)}"]
      [false,true].each do |truth|
        live = guards.filter_map do |guard|
          guard.except(atom) unless guard.key?(atom) && guard[atom] != truth
        end
        branch = guard_cases(live,keys,vars,budget,indent+"  ")
        return unless branch
        lines << "#{indent}case #{truth} =>" << branch
      end
      lines.join("\n")
    end

    def guard_partition(site,dir,id)
      groups = site.fetch("candidate_guards")
      keys = groups.flatten.flat_map(&:keys).uniq.sort
      unknown = {"status"=>"unknown","scope"=>"boolean_guard_partition","variables"=>keys}
      numeric = keys.select { |k| k.include?(" < ") }
      unknown["scope"] = "integer_guard_partition" unless numeric.empty?
      return unknown if site["truncated"] || keys.empty? || keys.size > 15 || groups.empty? || groups.any?(&:empty?)
      vars = keys.each_index.map { |i| "b#{i}" }
      params = []
      integers = {}
      keys.each_with_index do |key,i|
        name,bound = key.split(" < ",2)
        if bound
          return unknown unless /\A-?\d{1,310}\z/.match?(bound)
          x = integers[name] ||= "x#{i}"
          vars[i] = "(decide (#{x} < (#{bound} : Int)))"
        else
          params << "(b#{i} : Bool)"
        end
      end
      params.concat(integers.values.map { |x| "(#{x} : Int)" })
      proof = guard_cases(groups.flatten,keys,vars)
      return unknown unless proof
      terms = groups.map do |alternatives|
        tests = alternatives.map do |guard|
          atoms = guard.map { |key,v| "#{v ? '' : '!'}#{vars.fetch(keys.index(key))}" }
          atoms.empty? ? "true" : "(#{atoms.join(' && ')})"
        end
        "(if (#{tests.join(' || ')}) then 1 else 0)"
      end
      lean = "import Std\ntheorem uniqueCandidate #{params.join(' ')} :\n" \
             "    #{terms.join(' + ')} = (1 : Nat) := by\n#{proof}\n"
      unknown.merge(verify(dir,"guards_#{id}.lean",lean))
    end

    def guard_correspondence(scan,site,dir,id)
      result = {"status"=>"unknown","scope"=>"pure_source_selection"}
      text = scan.guard_sources[site.object_id]&.certificate(site,scan.units)
      text ? result.merge(verify(dir,"selection_#{id}.lean",text)) : result
    rescue Encoding::CompatibilityError, SystemStackError, KeyError, IndexError
      result
    end

    def guard_bytecode(scan,site,dir,id)
      result = {"status"=>"unknown","scope"=>"symbolic_eval_argument"}
      text = scan.guard_sources[site.object_id]&.bytecode_certificate
      text ? result.merge(verify(dir,"iseq_#{id}.lean",text)) : result
    rescue SystemStackError, KeyError, IndexError
      result
    end

    def run(argv)

      opts = {limit: 5000}
      parser = OptionParser.new do |p|
        p.banner = "gen_audit --app ROOT --out DIR [--runtime] [--model JSON [--wait-catalog]] [--limit N]"
        p.on("--wait-catalog", "Explore alternate wait cycles in --model") { opts[:wait_catalog] = true }
        p.on("-h","--help") { puts p; return 0 }
        p.on("--app DIR") { |v| opts[:root] = File.realpath(v) }
        p.on("--out DIR") { |v| opts[:dir] = File.expand_path(v) }
        p.on("--runtime", "Execute trusted specs") { opts[:runtime] = true }
        p.on("--model FILE") { |v| opts[:model] = JSON.parse(File.binread(v)) }
        p.on("--transaction-candidates FILE") do |v|
          candidates = JSON.parse(File.binread(v))
          raise ArgumentError, "transaction candidates must be a JSON object" unless candidates.is_a?(Hash)
          opts[:transaction_candidates] = candidates
        end
        p.on("--trim-candidate FILE", "Affine, polynomial or piecewise candidate in JSON") { |v| opts[:trim_candidate] = JSON.parse(File.binread(v)) }
        p.on("--trim-refinements N", Integer, "Send proved model counterexamples to OpenCode for up to N retries (0..3)") do |n|
          raise ArgumentError, "expected 0..3 trim refinements" unless (0..3).cover?(n)
          opts[:trim_refinements] = n
        end
        p.on("--trim-provider NAME", ["opencode"], "Send literal inputs and expectations to OpenCode") { opts[:trim_provider] = true }
        p.on("--transaction-provider NAME", ["opencode"], "Opt in to sending integer expressions and examples externally") { |v| opts[:transaction_provider] = v }
        p.on("--limit N", Integer) { |v| opts[:limit] = v }
      end
      raise ArgumentError, "unexpected arguments" unless parser.parse(argv).empty?
      raise ArgumentError, "--trim-refinements requires --trim-provider" if opts[:trim_refinements] && !opts[:trim_provider]
      raise ArgumentError, "choose one trim proposal source" if opts.key?(:trim_candidate) && opts[:trim_provider]
      raise ArgumentError, "--transaction-candidates and --transaction-provider cannot be used together" if opts[:transaction_candidates] && opts[:transaction_provider]
      raise ArgumentError, "--wait-catalog requires --model" if opts[:wait_catalog] && !opts.key?(:model)
      root,dir = opts.fetch(:root),opts.fetch(:dir)
      raise ArgumentError, "expected directory" unless File.directory?(root)
      FileUtils.mkdir_p(dir)
      scan = GenSourceAudit.new
      Dir.glob("**/*.rb",base:root).sort.each do |rel|
        next if rel.match?(%r{\A(?:vendor|tmp|node_modules|log|coverage)/})
        path = File.join(root,rel)
        next unless File.file?(path) && File.realpath(path).start_with?(root + "/")
        scan.scan(File.binread(path),rel)
      end
      report = {"scope"=>"audit_only","whole_program"=>"unknown","units"=>scan.units,
                "instructions"=>scan.coverage}
      if opts[:runtime]
        target = File.directory?(File.join(root,"spec")) ? File.join(root,"spec") : root
        doc,code = GenRuntime.execute(root,target,audit:true,guard_plan:GenGuardRuntime.plan(scan),job_delivery:opts[:model]&.dig("job_delivery"),db_deltas:GenDbDelta.enabled?(opts[:model]),
          outbox_table: opts[:model]&.dig("outbox_table"),
          db_snapshots: opts[:model]&.dig("db_snapshots") == true ? opts[:model]["db_operations"] : nil)
        doc.fetch("events").each do |event|
          next unless (data = event.delete("translation_input"))
          event["unit"] = scan.units.size
          scan.merge_runtime(data)
        end
        summarize_events(doc)
        report["runtime"] = doc.merge("exit_code"=>code)
      end
      report["translation"] = source_proof(scan,dir,report["runtime"])
      GenEvalBinding.bind(scan,report["runtime"]) if opts[:runtime]
      GenEvalScope.bind(scan,report["runtime"],dir) if opts[:runtime]
      equations = {}
      candidates = GenEvalStatic.analyze(scan,report["runtime"],dir) do |key,sha,equation|
        (equations[key] ||= {})[sha] = equation
      end
      report["eval_frame_candidates"] = candidates unless candidates.empty?
      if opts.key?(:model)
        report["schedule"] = schedule(opts[:model],dir,opts[:limit],report["runtime"],wait_catalog:opts[:wait_catalog])
        report["model_correspondence"] = "unknown"
      end
      scan.units.each_with_index do |unit,i|
        unit["dynamic"].each_with_index do |site,j|
          if (steps = scan.trim_rows[site.object_id])
            text = GenTrim.certificate(steps, site, scan.units)
            site["trim_steps"] = text ? verify(dir, "trim_#{i}_#{j}.lean", text) : {"status"=>"unknown"}
            chain = GenTrimChain.certificate(steps, scan.trim_links[site.object_id], site, scan.units)
            site["trim_chain"] = chain ? verify(dir, "trim_chain_#{i}_#{j}.lean", chain) : {"status"=>"unknown"}
            if (builder = scan.trim_paths[site.object_id])
              paths = builder.build(site, scan.units, steps, scan.trim_links[site.object_id])
              site["trim_paths"] = paths ? verify(dir, "trim_paths_#{i}_#{j}.lean", paths) : {"status"=>"unknown"}
              code = scan.trim_bytecode[site.object_id].build(site, scan.units, steps, scan.trim_links[site.object_id])
              site["trim_bytecode"] = code ? verify(dir, "trim_bytecode_#{i}_#{j}.lean", code) : {"status"=>"unknown"}
              raw = code && GenTrimDecode.certificate(scan.trim_bytecode[site.object_id].sequence, code)
              site["trim_decode"] = raw ? verify(dir, "trim_decode_#{i}_#{j}.lean", raw) : {"status"=>"unknown"}
              joint = raw && scan.trim_bytecode[site.object_id].correspondence(site, scan.units, steps, scan.trim_links[site.object_id])
              site["trim_correspondence"] = joint ? verify(dir, "trim_correspondence_#{i}_#{j}.lean", joint) : {"status"=>"unknown"}
              key = unit.values_at("path", "sha256") + site.values_at("line", "node_id")
              execution = joint && scan.trim_bytecode[site.object_id].execution(site, scan.units, steps,
                scan.trim_links[site.object_id], equations.fetch(key, {}))
              check = execution ? verify(dir, "trim_execution_#{i}_#{j}.lean", execution) : {}
              site["trim_execution"] = check.merge("model_status" => check.fetch("status", "unknown"),
                "status" => "unknown", "scope" => "selected_synthetic_integer_block")
              prefix = scan.trim_prefix[site.object_id].prefix_execution(site, scan.units, steps,
                scan.trim_links[site.object_id], equations.fetch(key, {}))
              check = prefix ? verify(dir, "trim_prefix_#{i}_#{j}.lean", prefix) : {}
              site["trim_prefix"] = check.merge("model_status" => check.fetch("status", "unknown"),
                "status" => "unknown", "scope" => "integer_prefix_and_selected_block")
              branch = !prefix && scan.trim_branch[site.object_id].prefix_execution(site, scan.units, steps,
                scan.trim_links[site.object_id], equations.fetch(key, {}))
              check = branch ? verify(dir, "trim_branch_#{i}_#{j}.lean", branch) : {}
              site["trim_branch"] = check.merge("model_status" => check.fetch("status", "unknown"),
                "status" => "unknown", "scope" => "conditional_integer_prefix_and_selected_block")
              flow = scan.trim_flow[site.object_id].prefix_execution(site, scan.units, steps,
                scan.trim_links[site.object_id], equations.fetch(key, {}))
              check = flow ? verify(dir, "trim_flow_#{i}_#{j}.lean", flow) : {}
              site["trim_flow"] = check.merge("model_status" => check.fetch("status", "unknown"),
                "status" => "unknown", "scope" => "statement_integer_prefix_and_selected_block")
              merge = !flow && scan.trim_merge[site.object_id].prefix_execution(site, scan.units, steps,
                scan.trim_links[site.object_id], equations.fetch(key, {}))
              check = merge ? verify(dir, "trim_merge_#{i}_#{j}.lean", merge) : {}
              site["trim_merge"] = check.merge("model_status" => check.fetch("status", "unknown"),
                "status" => "unknown", "scope" => "merged_integer_prefix_and_selected_block")
              models = [["trim_execution", execution, scan.trim_bytecode], ["trim_prefix", prefix, scan.trim_prefix],
                        ["trim_branch", branch, scan.trim_branch], ["trim_flow", flow, scan.trim_flow],
                        ["trim_merge", merge, scan.trim_merge]]
              models.each do |kind, source, builders|
                next unless source && site.dig(kind, "model_status") == "proved"
                builder = builders.fetch(site.object_id)
                rows = scan.trim_examples[builder.method_node]
                next unless rows
                site["trim_expectations"] = GenTrimExamples.check_examples(builder, rows, source, dir, "#{i}_#{j}")
                if opts.key?(:trim_candidate) || opts[:trim_provider]
                  site["trim_generalization"] = GenTrimGeneralization.check(builder, rows, source, dir, "#{i}_#{j}", opts)
                end
                break
              end
            end
          end
          if (trace = scan.substitution_rows[site.object_id])
            text = GenSubstitution.certificate(trace, site, scan.units)
            site["substitution_bytes"] = text ? verify(dir, "substitution_#{i}_#{j}.lean", text) : {"status"=>"unknown"}
            if (builder = scan.substitution_paths[site.object_id])
              path_text = builder.build(site,scan.units,trace)
              site["substitution_paths"] = path_text ? verify(dir,"substitution_paths_#{i}_#{j}.lean",path_text) : {"status"=>"unknown"}
            end
            GenSubstitution.observe(scan.units, report["runtime"], site, i) if opts[:runtime]
          end
          next unless site["candidate_guards"]
          site["guard_correspondence"] = guard_correspondence(scan,site,dir,"#{i}_#{j}")
          site["guard_bytecode"] = guard_bytecode(scan,site,dir,"#{i}_#{j}")
          site["guard_partition"] = guard_partition(site,dir,"#{i}_#{j}")
          key = [unit["path"],unit["sha256"],site["line"],site["node_id"]]
          if scan.eval_scopes.key?(key)
            selection = scan.guard_sources[site.object_id]&.selection
            site["selected_eval"] = GenEvalSelection.verify(selection,equations.fetch(key,{}),dir,"#{i}_#{j}")
          end
        end
      end
      GenGuardRuntime.bind(scan,report["runtime"]) if opts[:runtime]
      GenEvalObservation.bind(scan.units,report["runtime"],candidates) if opts[:runtime]
      if opts[:runtime]
        GenTrimCaller.bind(scan,report["runtime"],candidates) do |source, key|
          verify(dir, "trim_selection_#{key}.lean", source)
        end
      end
      schedules = []
      scan.units.each_with_index do |unit,index|
        unit.fetch("thread_models",[]).each do |entry|
          folder = "threads_#{schedules.size}"
          target = File.join(dir,folder)
          FileUtils.mkdir_p(target)
          result = schedule(entry.fetch("model"),target,opts[:limit])
          if entry["transaction_expressions"]
            result["sqlite_integer"] = GenSqliteInteger.check(target, entry.fetch("model"))
            result["integer_guard"] = GenIntegerGuard.check(target, entry)
            generated = GenTransactionProof.generate(entry.fetch("model"),entry.fetch("transaction_expressions"))
            if generated
              result["parametric_transaction"] = GenParametricTransaction.check(target,entry)
              agreement = GenTransactionAgreement.generate(entry.fetch("model"), entry.fetch("transaction_expressions"))
              result["transaction_agreement"] = agreement ? verify(target,"transaction_agreement.lean",agreement) : {"status"=>"unknown","reason"=>"unsupported_transaction"}
              result["transaction_agreement"]["scope"] = "concrete_initial_state"
              text, formulas, laws = generated
              result["symbolic_transaction"] = verify(target,"transaction_formulas.lean",text).merge("formulas"=>formulas,"variables"=>entry.fetch("model").fetch("db").keys,"scope"=>"integer_model")
              status = result.fetch("symbolic_transaction").fetch("status")
              status = laws.nil? ? "unknown" : "no_candidates" if !laws || laws.empty?
              result["symbolic_transaction"]["conservation"] = {"status"=>status,"candidates"=>laws || []}
              result["symbolic_transaction"]["proposals"] = GenTransactionProposal.analyze(target, entry.fetch("model"), entry.fetch("transaction_expressions"), text, opts)
              symbolic = result.fetch("symbolic_transaction")
              symbolic["run_laws"] = GenTransactionRunLaws.check(target, entry, symbolic.fetch("proposals"))
              symbolic["guarded_laws"] = GenGuardedLaws.check(target, entry, symbolic.fetch("run_laws"))
              groups = GenLawGroups.summarize(symbolic.fetch("run_laws"))
              symbolic["law_groups"] = groups if groups
              symbolic["law_basis"] = GenLawBasis.check(target, symbolic.fetch("run_laws")) if groups
            else
              result["symbolic_transaction"] = {"status"=>"unknown","reason"=>"expression_limit"}
            end
          end
          schedules << entry.merge("unit"=>index,"directory"=>folder,"result"=>result)
        end
      end
      report["thread_schedules"] = schedules unless schedules.empty?
      unresolved = scan.units.sum do |unit|
        unit["methods"].count { |m| m["status"] != "proved" } +
          unit["dynamic"].count { |d| d["status"] == "unknown" }
      end
      report["unresolved_sites"] = unresolved
      File.binwrite(File.join(dir,"audit.json"),JSON.pretty_generate(report))
      puts JSON.generate("units"=>scan.units.size,"methods_checked"=>scan.proofs.size,
        "thread_schedules"=>schedules.map { |r| r.dig("result","status") }.tally,
        "opcodes"=>scan.opcodes.size,"schedule"=>report.dig("schedule","status"),
        "eval_bindings"=>report.dig("runtime","eval_bindings"),
        "projection"=>report.dig("schedule","projection","status"),
        "certificate"=>report.dig("schedule","certificate","status"),"whole_program"=>"unknown")
      return 1 unless schedules.empty?
      return 1 if scan.units.empty? || (scan.proofs.empty? && !opts.key?(:model))
      return 1 if unresolved.positive? || scan.units.any? { |u| u["status"] != "compiled" || u.dig("binary_roundtrip","status") == "different" } || scan.proofs.any? { |row| row.first["status"] != "proved" }
      return 1 if opts[:runtime] && doc["events"].any? { |e| e["caller"] && e.dig("candidate_binding","status") != "observed" }
      return 1 if opts[:runtime] && doc["events"].any? { |e| e["kind"] == "matcher_body" && e["instance_check"] != "proved" }
      return 1 if opts[:runtime] && (code != 0 || doc["truncated"] || doc["errors"] != 0 ||
        doc["examples"].empty? || doc["examples"].values.any? { |v| v != "passed" })
      return 1 if opts[:model].is_a?(Hash) && (opts[:model].key?("job_classes") || opts[:model].key?("db_operations")) && report.dig("schedule","projection","status") != "compatible"
      return 1 if opts.key?(:model) && report.dig("schedule","certificate","status") != "proved"
      0
    rescue OptionParser::ParseError, SystemCallError, ArgumentError, JSON::ParserError, KeyError => e
      warn e.message
      2
    end
  end
end
