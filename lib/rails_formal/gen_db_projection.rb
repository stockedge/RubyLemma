# frozen_string_literal: true
require "digest"
require_relative "gen_db_delta"
module RailsFormal
  module GenDbProjection
    def configure_projection(spec)
      @alphabet = @job_classes ? @jobs.dup : []
      @alphabet = ["job"].product(@jobs,%w[ok retry crash drop]) if @job_outcomes
      if spec.key?("outbox_table")
        @outbox = spec["outbox_table"]
        raise ArgumentError,"invalid outbox table" unless @publication == "outbox" && @job_delivery &&
          GenDbDelta.outbox_target?(@outbox) && Hash === spec["db_operations"] &&
          spec["db_operations"].value?(["INSERT",@outbox.first])
      end
      @worker_process = spec.fetch("worker_process",false)
      raise ArgumentError,"worker requires payload" unless @worker_process == false ||
        (@worker_process == true && @outbox&.size == 3)
      snapshots = spec.fetch("db_snapshots",false)
      raise ArgumentError,"snapshots require row mapping" unless snapshots == false || (snapshots == true && GenDbDelta.enabled?(spec))
      @snapshot_targets = GenDbDelta.snapshot_mapping(spec["db_operations"]) if snapshots
      return unless spec.key?("db_operations")
      mapping = spec["db_operations"]
      @deltas = GenDbDelta.enabled?(spec)
      raise ArgumentError,"invalid db mapping" unless Hash === mapping && !mapping.empty? &&
        mapping.keys.sort == @initial["db"].keys.sort && mapping.values.uniq.size == mapping.size &&
        mapping.values.all? { |v| @deltas ? GenDbDelta.valid?(v) : Array === v && v.size == 2 && %w[INSERT DELETE UPDATE].include?(v[0]) &&
          String === v[1] && /\A[A-Za-z_][A-Za-z_0-9]*\z/.match?(v[1]) }
      commands = @threads.flatten(1).select { |c| c.first == "db_add" }
      if @deltas
        raise ArgumentError,"expected single-row updates" unless @counted && commands.all? { |c| c[3] == 1 }
        @db_labels = mapping.to_h { |key,v| [GenDbDelta.digest(*v.drop(1)),["write",key]] }
      else
        @db_labels = mapping.to_h { |key,(op,name)| [[op,Digest::SHA256.hexdigest(name)],["write",key]] }
      end
      @alphabet.concat(["recover"].product(@jobs)) if @publication == "outbox"
      @alphabet.concat(["publish"].product(@jobs,%w[ok crash])) if @publication
      @alphabet.concat(["enqueue"].product(@jobs)) if @job_delivery
      @nested = @threads.any? { |thread| thread.any? { |cmd| cmd.first == "savepoint" } }
      writes = @counted ? commands.map { |c| edge_label([nil,c]) }.uniq : @db_labels.values
      @alphabet.concat(writes + %w[begin commit rollback savepoint release rollback_to].map { |op| [op] })
    end

    def edge_label(event,child = nil,parent = nil)
      _,(op,key),outcome = event
      return ["publish",key,outcome] if op == "publish" && outcome
      return ["job",key,outcome] if @job_outcomes && outcome
      return key if @job_classes && outcome
      return unless @db_labels
      return ["recover",key] if op == "recover"
      return ["enqueue",key] if @job_delivery && op == "enqueue"
      return ["write",key,1,GenDbDelta.digest(event[1][2])] if @deltas && op == "db_add"
      return ["write",key,event[1][3]] if @counted && op == "db_add"
      return ["write",key] if op == "db_add"
      return unless %w[begin commit rollback savepoint release rollback_to].include?(op)
      if @outbox && op == "commit"
        label = [op,"outbox",*parent.fetch(:tx)[2].sort]
        @alphabet << label unless @alphabet.include?(label)
        return label
      end
      return [op] unless @snapshot_targets
      values = child[:tx] ? child[:tx][1] : child.fetch("db")
      label = [op,GenDbDelta.digest(@snapshot_targets,values.sort.map(&:last))]
      @alphabet << label unless @alphabet.include?(label)
      label
    end

    def project_transactions(doc,unknown)
      unknown = unknown.merge("scope"=>@job_classes ? "job_starts_and_db_operations" : "db_operations",
                              "alphabet"=>@alphabet)
      unknown["delivery"] = "serialized_once" if @job_delivery
      unknown["delivery"] = "sqlite_payload_read" if @outbox&.size == 3
      unknown["delivery"] = "sqlite_worker_process" if @worker_process
      unknown["affected_rows"] = "required" if @counted
      unknown["scope"] = @db_labels ? "job_outcomes_and_db_operations" : "job_outcomes" if @job_outcomes
      unknown["delta_scope"] = "single_row_integer_update" if @deltas
      unknown["snapshots"] = "sqlite_transaction_boundaries" if @snapshot_targets
      before_rows = inserted_rows = nil
      groups = {}
      stack = []
      staged = []
      committed = []
      immediate = {}
      names = []
      pending = nil
      total = 0
      doc.fetch("events").each do |e|
        next unless @db_labels || e["event"] == "perform_start.active_job"
        id = e["example"]
        tx = [id,e["thread"],e["connection"],e["transaction"]]
        case e["event"]
        when "start_transaction.active_record"
          return unknown if tx.any?(&:nil?) || stack.include?(tx)
          if stack.empty?
            return unknown if pending
            if @outbox
              return unknown unless e["outbox_target"] == GenDbDelta.digest(@outbox) && GenDbDelta.valid_outbox_rows?(e["outbox_rows"])
              before_rows = inserted_rows = e["outbox_rows"]
            end
            label = ["begin"]
          else
            return unknown if @outbox
            return unknown unless pending == ["savepoint",tx]
            label = ["savepoint"]
          end
          staged << [] if @job_delivery
          stack << tx
          pending = nil
        when "transaction.active_record"
          return unknown unless stack.last == tx && %w[commit rollback].include?(e["outcome"])
          stack.pop
          if @job_delivery
            requests = staged.pop
            (staged.last || committed).concat(requests) if e["outcome"] == "commit"
          end
          if stack.empty?
            return unknown if pending
            label = [e["outcome"]]
            if @outbox
              return unknown unless e["outbox_target"] == GenDbDelta.digest(@outbox) && GenDbDelta.valid_outbox_rows?(e["outbox_rows"])
              ids = e["outcome"] == "commit" ? requests.map { |r| r[3] } : []
              return unknown unless ids.all? { |id| String === id && /\A[0-9a-f]{64}\z/.match?(id) }
              expected = (before_rows + ids).sort
              unless ids.uniq == ids && (before_rows & ids).empty? && e["outbox_rows"] == expected &&
                (e["outcome"] == "rollback" || inserted_rows == expected)
                return unknown.merge("status"=>"mismatch","reason"=>"outbox_rows")
              end
              label += ["outbox",*requests.map { |r| @job_classes.key(r[2]) }.sort] if e["outcome"] == "commit"
            end
          else
            op = e["outcome"] == "commit" ? "release" : "rollback_to"
            return unknown unless pending == [op,tx]
            label = [op]
          end
          pending = nil
        when "sql.active_record"
          return unknown if e["exception"] || pending
          case e["operation"]
          when "SELECT" then next
          when "BEGIN","COMMIT","ROLLBACK"
            return unknown if stack.size > 1
            next
          when "SAVEPOINT"
            return unknown unless @nested && stack.last && stack.last.take(3) == tx.take(3)
            name = e["savepoint_digest"]
            return unknown unless name && !names.include?(name)
            names << name
            pending = ["savepoint",tx]
            next
          when "RELEASE","ROLLBACK_TO"
            return unknown unless stack.size > 1 && stack.last(2).include?(tx)
            return unknown if names.empty? || names.pop != e["savepoint_digest"]
            pending = [e["operation"].downcase,stack.last]
            next
          end
          return unknown unless stack.last == tx
          if @outbox && e["operation"] == "INSERT" && e["table_digest"] == Digest::SHA256.hexdigest(@outbox.first)
            return unknown unless GenDbDelta.valid_outbox_rows?(e["outbox_rows"])
            inserted_rows = e["outbox_rows"]
          end
          if @deltas
            return unknown unless e["operation"] == "UPDATE" && String === e["delta_digest"]
            label = @db_labels[e["row_digest"]]
          else
            label = @db_labels[[e["operation"],e["table_digest"]]]
          end
          return unknown unless label
          if @counted
            n = e["affected_rows"]
            return unknown unless Integer === n && n >= 0
            label = label + [n]
            label << e["delta_digest"] if @deltas
          end
        when "producer_stopped"
          return unknown unless @outbox && !committed.empty? && committed.first.take(2) == tx.take(2)
          label = ["publish",@job_classes.key(committed.first[2]),"crash"]
        when "deserialize"
          next unless @outbox && e["recovered"]
          index = committed.index { |r| r[0] == id && r[2,2] == e.values_at("job_class","job_digest") }
          return unknown unless index
          committed.delete_at(index)
          label = ["recover",@job_classes.key(e["job_class"])]
        when "raw_enqueue_return","enqueue.active_job","enqueue_at.active_job"
          next unless @job_delivery
          return unknown unless Integer === e["attempt"] && e["attempt"] >= 0
          next if e["attempt"].positive? # retry, checked by pair_outcomes
          job = @job_classes.key(e["job_class"])
          key = e.values_at("example","thread","job_class","job_digest","job_object")
          return unknown unless job && !key.any?(&:nil?) && e["enqueued"] == true
          if e["event"] == "raw_enqueue_return"
            unless stack.empty?
              return unknown unless stack.last.take(2) == key.take(2)
              return unknown.merge("status"=>"mismatch","reason"=>"published_before_commit")
            end
            if committed.empty?
              return unknown if @outbox
              return unknown if immediate.key?(key)
              immediate[key] = true
              next
            else
              return unknown.merge("status"=>"mismatch","reason"=>"publication_order") unless committed.shift == key
            end
            next unless @publication
            label = ["publish",job,"ok"]
          else
            return unknown unless e["aborted"] == false && e["exception"] == false
            if stack.empty?
              return unknown unless immediate.delete(key)
            else
              return unknown unless stack.last.take(2) == key.take(2)
              staged.last << key
            end
            label = ["enqueue",job]
          end
        when "perform_start.active_job"
          next unless @job_classes
          label = @job_classes.key(e["job_class"])
          return unknown unless label && !e["job_digest"].to_s.empty?
        else
          next
        end
        if @snapshot_targets && Array === label && label.size == 1
          return unknown unless String === e["snapshot_digest"]
          label = label + [e["snapshot_digest"]]
        end
        return unknown unless id && doc["examples"].key?(id) && (total += 1) <= 256
        row = groups[id] ||= {"example"=>id,"observations"=>[],"ids"=>{}}
        if String === label
          return unknown if (row["ids"][label] ||= e["job_digest"]) != e["job_digest"]
          label = ["job",label,e.fetch("observed_outcome")] if @job_outcomes
        end
        row["observations"] << label
      end
      return unknown unless committed.empty? && immediate.empty?
      return unknown if !stack.empty? || pending || groups.empty?
      rows = groups.values
      rows.each do |row|
        ids = row.delete("ids")
        return unknown if @job_classes && ids.values.uniq.size != @jobs.size
        row["path"] = projection_path(row["observations"])
      end
      unknown.merge("examples"=>rows,"status"=>rows.all? { |r| r["path"] } ? "compatible" : "mismatch")
    end
  end
end
