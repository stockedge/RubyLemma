# frozen_string_literal: true
require_relative "yarv_inference"
require_relative "yarv_observation"
require_relative "yarv_db_updates"
require_relative "yarv_db_transactions"
require_relative "yarv_db_publications"

module RailsFormal
  # A proof about the extracted equalities, never a contract for unseen executions.
  class YarvObservedLaws < YarvInference
    def analyze(root:,dir:,candidates:nil,mapping:nil,relations:false,preservation:false,transactions:false)
      preservation = true if transactions
      report = {"status"=>"unknown","scope"=>"observed_integer_equality_consequences",
                "project_proof"=>"unknown","unseen_executions"=>"unknown"}
      project = YarvSpecProject.new(root,diagnostic:true)
      observation = YarvObservation.analyze(root:root,dir:dir,mapping:mapping)
      report["observation"] = observation
      return report unless observation["status"] == "observed" && project.digest == observation["source_sha256"]
      rows = bind_sites(project,observation.fetch("events"))
      report["sites"] = rows
      groups = rows.group_by { |row| row.fetch("accessor") }
      identity = {"source_sha256"=>project.digest}
      if mapping
        report["scope"] = "observed_db_equality_and_delta_consequences"
        identity["mapping"] = mapping
        pairs = report["pairs"] = transitions(rows,mapping)
        pairs.group_by { |p| p.fetch("accessor") }.each do |name,entries|
          groups["delta:#{name}"] = entries
        end
      end
      if preservation
        relations = true
        traces = observation.fetch("traces")
        isolated = transactions && traces.values.any? { |events| events.any? { |e| e.fetch("connection") != 0 } }
        if isolated
          intervals = observation.fetch("intervals")
          traces,chains = YarvDbPublications.writers(traces,intervals)
          report["overlap_span_count"] = intervals.values.sum(&:size)
          report["writer_connections"] = traces.values.map { |events| events.first.fetch("connection") }
          report["writer_chains"] = chains
        end
        steps = YarvDbUpdates.extract_steps(traces,isolated:isolated)
        report["update_count"] = steps.size
        if transactions
          blocks = YarvDbTransactions.blocks(traces,steps)
          raise ArgumentError,"writer count mismatch" if isolated && blocks.size != traces.size
          report["transaction_count"] = blocks.size
          report["rollback_count"] = blocks.count { |b| !b[2] }
        end
      end
      if relations
        report["scope"] = "observed_db_joint_relations"
        states = snapshots(observation.fetch("traces"),mapping)
        report["snapshot_count"] = states.size
        cross = identity["relations"] = relation_groups(states,mapping,groups)
      end
      unless candidates
        bounds = parallel(groups.keys.sort) do |name|
          values = groups.fetch(name).map { |r| r.fetch("expected") }.uniq.sort
          singleton = cross&.key?(name) ? "use equal endpoints and step 1" : "use its value and its successor with step 1"
          response_json(<<~PROMPT)
            No tools. Return only raw JSON {"lower":integer,"upper":integer,"step":integer}.
            Infer a bounded arithmetic progression containing all these integers: #{JSON.generate(values)}.
            Use the smallest and largest observations as endpoints and the largest positive step
            dividing all differences. For a singleton #{singleton}.
          PROMPT
        end
        candidates = identity.merge("bounds"=>bounds)
        report["model"] = GenOpencode::MODEL
      end
      raise ArgumentError unless Hash === candidates && candidates.except("bounds").eql?(identity)
      bounds = candidates.fetch("bounds")
      raise ArgumentError unless Hash === bounds && bounds.keys.sort == groups.keys.sort
      bounds.each_value do |b|
        raise ArgumentError unless Hash === b && b.keys.sort == %w[lower step upper] &&
          b.values.all? { |v| Integer === v && v.bit_length <= 256 }
      end
      File.binwrite(File.join(dir,"candidates.json"),JSON.pretty_generate(candidates))
      report["candidates"] = candidates
      proof = File.binread(File.join(dir,"observations.lean")).force_encoding("UTF-8")
      raise ArgumentError unless Digest::SHA256.hexdigest(proof) == observation.fetch("certificate").fetch("sha256")
      proof << laws(rows,bounds)
      proof << delta_laws(pairs,bounds) if mapping
      proof << relation_laws(states,cross,bounds) if relations
      if preservation
        report["scope"] = "modeled_sql_update_sequences"
        proof << YarvDbUpdates.proof(steps,cross,bounds)
      end
      if transactions
        report["scope"] = "modeled_sql_transaction_sequences"
        proof << YarvDbTransactions.proof(blocks,cross,bounds)
        if isolated
          report["scope"] = "observed_isolation_and_modeled_writer_sequences"
          proof << YarvDbPublications.proof(chains,cross,bounds)
          proof << YarvDbPublications.interval_proof(intervals)
        end
      end
      cert = GenAudit.verify(dir,"observed_laws.lean",proof)
      report.merge("certificate"=>cert,"status"=>cert.fetch("status"))
    rescue Unavailable
      report.merge("status"=>"blocked","reason"=>"OpenCode unavailable or timed out")
    rescue ArgumentError, KeyError, TypeError, JSON::ParserError, SystemCallError => e
      report.merge("reason"=>e.message)
    end

    private

    def bind_sites(project,events)
      index = {}
      project.nodes.each do |file,nodes|
        calls = YarvCoverage.inventory(nodes,spans:true)
        raise ArgumentError unless YarvCoverage.compare_sites(project,file,calls,[]).empty?
        calls.each do |site|
          raise ArgumentError,"requires extracted positive integer eq on a named accessor" unless
            site["extraction_status"] == "extracted" && !site["static_skipped"] &&
            site["accessor"] && site["polarity"] == "to" && Integer === site["expected"]
          key = [file,project.manifest["sha256"].fetch(file),site["line"],site["column"],site["site_sha256"]]
          raise ArgumentError if index.key?(key)
          index[key] = site
        end
      end
      seen = {}
      rows = events.map do |event|
        key = event.values_at("file","file_sha256","line","column","site_sha256")
        site = index.fetch(key)
        raise ArgumentError unless site.all? { |k,v| !event.key?(k) || event[k].eql?(v) } &&
          event.fetch("actual").eql?(site["expected"])
        seen[key] = true
        event.merge(site.slice("start_offset","end_offset","extraction_status"))
      end
      raise ArgumentError if rows.empty? || seen.size != index.size
      rows
    end

    def snapshots(traces,mapping)
      raise ArgumentError,"need distinct targets" unless mapping.size >= 2 &&
        mapping.values.map { |target| target.drop(1) }.uniq.size == mapping.size
      states = traces.values.flatten(1).filter_map do |entry|
        state = entry.fetch("state")
        next if state == [] && %w[DEFER IMPLICIT_START DEFER_SAVEPOINT DEFER_RELEASE DEFER_ROLLBACK_TO].include?(entry["op"])
        raise ArgumentError,"missing DB cell" unless Array === state && state.size == mapping.size &&
          state.all? { |v| Integer === v }
        state
      end
      raise ArgumentError,"no snapshots" if states.empty?
      states
    end

    def relation_groups(states,mapping,groups)
      names = mapping.keys.sort
      cross = {}
      names.each_index.to_a.combination(2) do |i,j|
        %w[sum difference].each do |op|
          key = "#{op}:#{names[i]}:#{names[j]}"
          cross[key] = [i,j,op]
          groups[key] = states.map { |s| {"expected"=>op == "sum" ? s[i]+s[j] : s[i]-s[j]} }
        end
      end
      cross
    end

    def relation_laws(states,cross,bounds)
      names = bounds.keys.sort
      rules = cross.map do |key,(i,j,op)|
        "(#{i},#{j},#{op == 'sum'},law#{names.index(key)})"
      end
      <<~LEAN

        def sampledStates : List (List Int) := #{JSON.generate(states)}
        abbrev CellRule := Nat × Nat × Bool × Progression
        def cellRules : List CellRule := [#{rules.join(", ")}]
        def cellOK (s : List Int) (r : CellRule) : Bool :=
          match s[r.1]?, s[r.2.1]? with
          | some x, some y =>
            let p := r.2.2.2
            decide (0 < p.step ∧ r.1 < r.2.1) &&
              p.accepts (if r.2.2.1 then x + y else x - y)
          | _, _ => false
        theorem jointCellCoverage :
            sampledStates.all (fun s => cellRules.all (cellOK s)) = true := by decide
        theorem cellConsequence (s : List Int) (hs : s ∈ sampledStates)
            (r : CellRule) (hr : r ∈ cellRules) (x y : Int)
            (a : s[r.1]? = some x) (b : s[r.2.1]? = some y) :
            r.2.2.2.accepts (if r.2.2.1 then x + y else x - y) = true := by
          have ok := List.all_eq_true.mp (List.all_eq_true.mp jointCellCoverage s hs) r hr
          simp only [cellOK, a, b, Bool.and_eq_true] at ok
          exact ok.2

        theorem conservedSum (r : CellRule) (hr : r ∈ cellRules)
            (add : r.2.2.1 = true) (fixed : r.2.2.2.lo = r.2.2.2.hi)
            (s t : List Int) (hs : s ∈ sampledStates) (ht : t ∈ sampledStates)
            (x y u v : Int) (a : s[r.1]? = some x) (b : s[r.2.1]? = some y)
            (c : t[r.1]? = some u) (d : t[r.2.1]? = some v) :
            u - x = y - v := by
          have first := cellConsequence s hs r hr x y a b
          have last := cellConsequence t ht r hr u v c d
          simp [Progression.accepts, add] at first last
          omega
      LEAN
    end

    def transitions(rows,mapping)
      pairs = mapping.keys.sort.flat_map do |name|
        rows.select { |r| r.fetch("accessor") == name }.group_by { |r| r.fetch("example") }.flat_map do |_,events|
          events.each_cons(2).map do |a,b|
            {"accessor"=>name,"from"=>a.fetch("event"),"to"=>b.fetch("event"),
             "expected"=>b.fetch("expected") - a.fetch("expected")}
          end
        end
      end
      raise ArgumentError,"missing within-example DB transitions" if mapping.empty? ||
        pairs.map { |p| p["accessor"] }.uniq != mapping.keys.sort
      pairs
    end

    def delta_laws(pairs,bounds)
      data = pairs.map do |p|
        i = bounds.keys.sort.index("delta:#{p.fetch('accessor')}")
        "(#{p.fetch('from')},#{p.fetch('to')},law#{i})"
      end
      <<~LEAN

        def changes : List (Nat × Nat × Progression) := [#{data.join(", ")}]
        def changeOK (r : Nat × Nat × Progression) : Bool :=
          match observedInts[r.1]?, observedInts[r.2.1]? with
          | some (some x), some (some y) =>
            decide (r.1 < r.2.1 ∧ 0 < r.2.2.step ∧ r.2.2.lo ≤ r.2.2.hi) &&
              r.2.2.accepts (y - x)
          | _, _ => false

        theorem jointChanges : changes.all changeOK = true := by decide
        theorem deltaConsequence (r : Nat × Nat × Progression) (h : r ∈ changes)
            (x y : Int) (a : observedInts[r.1]? = some (some x))
            (b : observedInts[r.2.1]? = some (some y)) :
            r.2.2.accepts (y - x) = true := by
          have ok := List.all_eq_true.mp jointChanges r h
          simp only [changeOK, a, b, Bool.and_eq_true] at ok
          exact ok.2
      LEAN
    end

    def laws(rows,bounds)
      names = bounds.keys.sort
      defs = names.each_with_index.map do |name,i|
        lo,hi,step = bounds.fetch(name).values_at("lower","upper","step")
        "def law#{i} : Progression := ⟨#{lo},#{hi},#{step}⟩"
      end
      data = rows.map { |r| "(#{r.fetch('expected')},law#{names.index(r.fetch('accessor'))})" }
      <<~LEAN

        -- Source sites and candidate mapping SHA-256: #{Digest::SHA256.hexdigest(JSON.generate([rows,bounds]))}
        structure Progression where
          lo : Int
          hi : Int
          step : Int

        def Progression.accepts (p : Progression) (x : Int) : Bool :=
          decide (p.lo ≤ x ∧ x ≤ p.hi ∧ (x - p.lo) % p.step = 0)

        #{defs.join("\n")}
        def requirements : List (Int × Progression) := [#{data.join(", ")}]

        theorem sourceComparisons :
            requirements.map (fun r => (ObservationValue.int r.1, ObservationValue.int r.1, true)) =
              observations := by rfl

        def covers (r : Int × Progression) : Bool :=
          decide (0 < r.2.step ∧ r.2.lo < r.2.hi) &&
          r.2.accepts r.1 && r.2.accepts r.2.lo && r.2.accepts r.2.hi

        theorem jointCoverage : requirements.all covers = true := by decide

        theorem generalizes (r : Int × Progression) (h : r ∈ requirements) :
            (∀ x : Int, x = r.1 → r.2.accepts x = true) ∧
            (∃ x : Int, x ≠ r.1 ∧ r.2.accepts x = true) := by
          have ok := List.all_eq_true.mp jointCoverage r h
          simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at ok
          obtain ⟨⟨⟨⟨_,lt⟩,target⟩,low⟩,high⟩ := ok
          refine ⟨fun x hx => hx.symm ▸ target, ?_⟩
          by_cases same : r.2.lo = r.1
          · exact ⟨r.2.hi, by omega, high⟩
          · exact ⟨r.2.lo, same, low⟩
      LEAN
    end
  end
end
