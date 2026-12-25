# frozen_string_literal: true
module RailsFormal
  module GenJobProjection
    def project_jobs(doc)
      unknown = {"status"=>"unknown","scope"=>"perform_start_order"}
      return unknown unless doc && doc["errors"] == 0 && doc["truncated"] == false &&
        doc.fetch("exit_code",0) == 0 && doc["examples"].values.all? { |s| s == "passed" }
      return unknown.merge("scope"=>"worker_process") unless Array === doc["events"] && worker_batches_valid?(doc["events"])
      if @publication
        # Active Job notifications alone cannot witness durable storage.
        return unknown.merge("scope"=>"publication") unless (@publication == "callback" || @outbox) && @db_labels && @job_delivery
      end
      if @job_outcomes
        unknown["scope"] = "job_outcomes"
        if @job_delivery
          if @outbox&.size == 3
            status,events = check_worker_reads(doc["events"])
            return unknown.merge("scope"=>"outbox_payload","status"=>status) unless events
            doc = doc.merge("events"=>events)
          end
          status = check_delivery(doc)
          return unknown.merge("status"=>status,"scope"=>"job_delivery") unless status == "compatible"
        end
        paired = pair_outcomes(doc["events"])
        return unknown unless paired
        doc = doc.merge("events"=>paired)
      end
      return project_transactions(doc,unknown) if @db_labels || @job_outcomes
      events = doc["events"].select { |e| e["event"] == "perform_start.active_job" }
      return unknown if events.empty? || events.size > 256 || events.any? { |e|
        !e["example"] || !doc["examples"].key?(e["example"]) ||
        !@job_classes.value?(e["job_class"]) || e["job_digest"].to_s.empty?
      }
      rows = events.group_by { |e| e["example"] }.map do |example,starts|
        ids = starts.group_by { |e| e["job_class"] }.transform_values { |es| es.map { |e| e["job_digest"] }.uniq }
        return unknown unless ids.size == @jobs.size && ids.values.all?(&:one?) &&
          ids.values.flatten.uniq.size == @jobs.size
        observed = starts.map { |e| @job_classes.key(e["job_class"]) }
        {"example"=>example,"starts"=>observed,"path"=>projection_path(observed)}
      end
      unknown.merge("examples"=>rows,"status"=>rows.all? { |r| r["path"] } ? "compatible" : "mismatch")
    end

    def worker_batches_valid?(events)
      seen = {}
      remaining = {}
      example = nil
      seq = 0
      stopped = false
      events.each do |e|
        return false if e["event"] == "worker_failed"
        run,pid = e.values_at("worker_run","worker_pid")
        if !remaining.empty?
          return false unless remaining.key?(run) && remaining[run][0] == pid && example == e["example"] &&
            e["thread"].to_s.start_with?("#{run}:") && e["event"] != "worker_batch" && e["worker_seq"] == seq
          seq += 1
          remaining.delete(run) if (remaining[run][1] -= 1).zero?
          return false unless (e["event"] == "producer_stopped") == (stopped && remaining.empty?)
        elsif e["event"] == "worker_batch"
          example = e["example"]
          runs = e["runs"]
          stopped = e["stopped"] == true
          return false if stopped && (!@worker_process || !@outbox || @outbox.size != 3)
          return false unless example && Hash === runs && runs.size.between?(1,16) &&
            run == (runs.keys.first if runs.size == 1)
          runs.each do |token,pair|
            return false unless String === token && /\A[0-9a-f]{32}\z/.match?(token) && !seen[token] &&
              Array === pair && pair.size == 2 && Integer === pair[0] && pair[0].positive? &&
              Integer === pair[1] && pair[1].between?(1,9999)
            seen[token] = true
            remaining[token] = pair.dup
          end
          return false unless remaining.values.map(&:first).uniq.size == runs.size &&
            remaining.values.sum(&:last) == e["count"]
          seq = 0
        elsif e["event"] == "producer_stopped" || run || pid || e.key?("worker_seq") || (@worker_process &&
            %w[outbox_read deserialize perform_start.active_job perform.active_job].include?(e["event"]))
          return false
        end
      end
      remaining.empty? && (!@worker_process || !seen.empty?)
    end

    # One accepted serialization, one deserialization and one start per
    # attempt. The sender and receiver may be on different threads.
    def check_worker_reads(events)
      prepared = {}
      recovering = {}
      checkpoint = nil
      persisted = {}
      reads = {}
      filtered = []
      snapshot = inserted = file = nil
      events.each do |e|
        key = e.values_at("example","job_digest")
        name = e["event"]
        return ["unknown"] if e.key?("recovered")
        checkpoint = nil unless name == "producer_stopped"
        if %w[start_transaction.active_record transaction.active_record].include?(name) ||
            (name == "sql.active_record" && e["operation"] == "INSERT" &&
              e["table_digest"] == Digest::SHA256.hexdigest(@outbox.first))
          rows = e["outbox_payloads"]
          return ["unknown"] unless Hash === rows && GenDbDelta.valid_outbox_rows?(e["outbox_rows"]) &&
            rows.keys.all?(String) && rows.keys.sort == e["outbox_rows"] &&
            rows.values.all? { |v| String === v && /\A[0-9a-f]{64}\z/.match?(v) } && String === e["outbox_file"] && /\A[0-9a-f]{64}\z/.match?(e["outbox_file"])
          file ||= e["outbox_file"]
          return ["mismatch"] unless file == e["outbox_file"]
          case name
          when "start_transaction.active_record"
            return ["unknown"] if snapshot
            snapshot = inserted = rows
          when "sql.active_record"
            inserted = rows
          when "transaction.active_record"
            return ["unknown"] unless snapshot
            if e["outcome"] == "commit"
              return ["mismatch"] unless rows == inserted && snapshot.all? { |k,v| rows[k] == v }
              checkpoint = [e["worker_run"],rows.keys - snapshot.keys]
              checkpoint.last.each do |id|
                persisted[[key.first,id]] = rows[id]
              end
            elsif rows != snapshot
              return ["mismatch"]
            end
            snapshot = nil
          end
        elsif name == "producer_stopped"
          return ["unknown"] unless checkpoint && checkpoint.first && checkpoint.first == e["worker_run"] &&
            !checkpoint.last.empty?
          checkpoint.last.each { |id| recovering[[key.first,id]] = checkpoint.first }
        elsif name == "serialize" && e["attempt"] == 0 && !persisted.key?(key)
          return ["unknown"] if prepared.key?(key) || !e["body_digest"]
          prepared[key] = e["body_digest"]
          next
        elsif name == "outbox_read"
          return ["unknown"] unless persisted.key?(key) && !reads.key?(key) && e["thread"]
          return ["mismatch"] unless file == e["outbox_file"] && persisted[key] == e["body_digest"]
          reads[key] = e["thread"]
        elsif name == "deserialize" && e["attempt"] == 0
          return ["unknown"] unless reads.delete(key) == e["thread"] && e["thread"] && persisted.key?(key)
          if (producer = recovering.delete(key))
            return ["unknown"] unless e["worker_run"] && e["worker_run"] != producer && prepared.key?(key)
            e = e.merge("recovered"=>true)
          end
          body = persisted.delete(key)
          return ["mismatch"] unless body == e["body_digest"] && (!prepared.key?(key) || prepared.delete(key) == body)
        end
        filtered << e
      end
      return ["unknown"] if snapshot || !persisted.empty? || !reads.empty? || !prepared.empty?
      ["compatible",filtered]
    end

    def check_delivery(doc)
      pending = {}
      accepted = {}
      received = {}
      counts = Hash.new(0)
      doc.fetch("events").each do |e|
        name = e["event"]
        next unless %w[serialize deserialize raw_enqueue_return perform_start.active_job].include?(name)
        key = e.values_at("example","job_class","job_digest")
        return "unknown" unless doc["examples"].key?(key.first) && @job_classes.value?(key[1]) &&
          !key.last.to_s.empty? && e["job_object"] && e["thread"]
        unless name == "raw_enqueue_return"
          return "unknown" unless Integer === e["attempt"] && e["attempt"] >= 0
          unless name == "perform_start.active_job"
            return "unknown" unless /\A[0-9a-f]{64}\z/.match?(e["payload_digest"].to_s)
          end
        end
        instance = e.values_at("thread","job_object")
        case name
        when "serialize"
          return "unknown" if pending[key]
          return "mismatch" unless e["attempt"] == counts[key]
          pending[key] = [instance,e["payload_digest"]]
        when "raw_enqueue_return"
          return "unknown" unless e["attempt"] == counts[key]
          sender,digest = pending.delete(key)
          return "unknown" unless sender == instance && e["enqueued"] == true
          return "mismatch" if accepted[key] || received[key]
          accepted[key] = digest
        when "deserialize"
          return "mismatch" if received[key] || e["attempt"] != counts[key]
          if @outbox&.size == 3 && e["recovered"]
            return "unknown" if accepted.key?(key) || pending.key?(key)
          else
            return "unknown" unless accepted.key?(key)
            return "mismatch" unless accepted.delete(key) == e["payload_digest"]
          end
          received[key] = instance
        when "perform_start.active_job"
          return "unknown" unless received.delete(key) == instance
          counts[key] += 1
          return "mismatch" unless e["attempt"] == counts[key]
        end
      end
      pending.empty? && accepted.empty? && received.empty? && !counts.empty? ? "compatible" : "unknown"
    end

    # Preserve start order even for nested jobs. A normal framework return
    # does not attest a broker acknowledgement or an external effect.
    def pair_outcomes(events)
      active = {}
      running = {}
      enqueues = {}
      rows = events.map(&:dup)
      # Rails may announce success before after_all_transactions_commit.
      # Correlate the actual framework adapter return up to the next attempt.
      attempts = {}
      returns = Hash.new { |h,k| h[k] = [] }
      rows.each do |e|
        key = e.values_at("example","job_digest")
        case e["event"]
        when "perform_start.active_job"
          attempts[key] = e
        when "raw_enqueue_return"
          returns[attempts[key].object_id] << e if attempts.key?(key)
        end
      end
      rows.each do |e|
        name = e["event"]
        enqueue = %w[enqueue.active_job enqueue_at.active_job].include?(name)
        next unless enqueue || %w[perform_start.active_job perform.active_job enqueue_retry.active_job
                       retry_stopped.active_job discard.active_job].include?(name)
        key = e.values_at("example","thread","job_class","job_digest")
        next if enqueue && !active.key?(key)
        return if key.any?(&:nil?) || ![true,false].include?(e["exception"]) ||
                  ![true,false].include?(e["aborted"])
        if name == "perform_start.active_job"
          identity = [key[0],key[3]]
          return if running[identity] || e.key?("observed_outcome") || e["exception"] || e["aborted"]
          running[identity] = true
          active[key] = e
          next
        end
        start = active[key]
        return unless start
        if enqueue
          return if enqueues.key?(key) || start.key?("observed_outcome") ||
                    ![true,false].include?(e["enqueued"])
          enqueues[key] = e
        elsif name == "perform.active_job"
          return if enqueues.key?(key)
          active.delete(key)
          running.delete([key[0],key[3]])
          if e["exception"] || e["aborted"]
            start["observed_outcome"] = "failed"
          else
            start["observed_outcome"] ||= "ok"
          end
        else
          return if start.key?("observed_outcome") || e["exception"] || e["aborted"]
          if name == "enqueue_retry.active_job"
            return unless enqueues.key?(key)
            request = enqueues.delete(key)
            accepted = request["enqueued"] && !request["aborted"] && !request["exception"]
            if accepted
              evidence = returns[start.object_id]
              return unless evidence.size == 1 && request["job_object"] &&
                evidence.first.values_at("job_object","thread","job_class") ==
                  request.values_at("job_object","thread","job_class") &&
                [true,false].include?(evidence.first["enqueued"])
              accepted = evidence.first["enqueued"]
            end
            start["observed_outcome"] = accepted ? "retry" : "failed"
          else
            start["observed_outcome"] = "drop"
          end
        end
      end
      rows if active.empty?
    end

    # Product of the finite graph and the position in the observed word.
    # An already acknowledged job consumes a scheduler step but no attempt.
    def projection_path(observed)
      queue = [[0,0]]
      parents = {queue.first=>nil}
      queue.each do |state|
        id,pos = state
        if graph[id][0].zero? && pos == observed.size
          path = []
          while state
            path << state.first
            state = parents[state]
          end
          return path.reverse
        end
        @attempt_edges[id].each do |to,label|
          next if label && label != observed[pos]
          child = [to,label ? pos+1 : pos]
          next if parents.key?(child)
          parents[child] = state
          queue << child
        end
      end
      nil
    end

    def projection_lean(projection)
      return "" unless projection && projection["status"] == "compatible"
      labels = @attempt_edges.map do |edges|
        tuples = edges.uniq.map { |to,key| "(#{to}, #{key ? [@alphabet.index(key)] : []})" }
        "[" + tuples.join(", ") + "]"
      end
      prefix = "def attemptLabels : List (List (Nat \u00d7 List Nat)) := [#{labels.join(", ")}]\n"
      prefix + projection["examples"].uniq { |row| (row["observations"] || row["starts"]) }.each_with_index.map do |row,i|
        path = row["path"]
        lines = ["theorem observedPath#{i} : Reachable (edges graph) 0 #{path.last} := by",
                 "  have h0 : Reachable (edges graph) 0 0 := .init"]
        path.each_cons(2).with_index do |(_,to),j|
          lines << "  have h#{j+1} : Reachable (edges graph) 0 #{to} := .step h#{j} (by decide +kernel)"
        end
        lines << "  exact h#{path.size-1}"
        observed = (row["observations"] || row["starts"]).map { |key| @alphabet.index(key) }
        sequence = path.each_cons(2).map do |from,to|
          labels = @attempt_edges[from].select { |child,_| child == to }.map(&:last).uniq
          raise ArgumentError, "ambiguous attempt label" unless labels.size == 1
          labels.first ? [@alphabet.index(labels.first)] : []
        end
        lines << "def observedSteps#{i} : List (List Nat) := #{sequence}"
        lines << "theorem observedStarts#{i} : observedSteps#{i}.flatten = #{observed} := by decide +kernel"
        path.each_cons(2).with_index do |(from,to),j|
          lines << "theorem observedEdge#{i}_#{j} : (#{to}, observedSteps#{i}[#{j}]!) \u2208 attemptLabels[#{from}]! := by decide +kernel"
        end
        lines.join("\n") + "\n"
      end.join
    end
  end
end
