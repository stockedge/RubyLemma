# frozen_string_literal: true
require "prism"
require_relative "yarv_locks"
require_relative "yarv_index_sites"
require_relative "yarv_eval_origins"
require_relative "yarv_eval_candidates"

module RailsFormal
  module YarvMemory
    module_function

    def literal(node)
      case node
      when Prism::IntegerNode then ["integer",node.value] if node.value >= 0
      when Prism::SymbolNode then ["symbol",node.unescaped]
      when Prism::StringNode then ["string",node.unescaped]
      end
    end

    # TracePoint does not expose the index argument. Only bind unique sites
    # with a literal key and an unambiguous native method on that line.
    def sites(file)
      tree = Prism.parse_file(file)
      raise ArgumentError,"parse error" unless tree.success?
      index = Hash.new { |h,k| h[k] = [] }
      todo = [tree.value]
      until todo.empty?
        node = todo.pop
        todo.concat(node.compact_child_nodes)
        ops = case node
              when Prism::IndexOperatorWriteNode
                {"[]"=>"beginUpdate","[]="=>"finishUpdate"}
              when Prism::IndexAndWriteNode, Prism::IndexOrWriteNode
                {"[]"=>nil,"[]="=>nil}
              when Prism::CallNode
                next unless %i[[] []=].include?(node.name)
                {node.name.to_s=>(node.name == :[] ? "read" : "write")}
              else next
              end
        args = node.arguments&.arguments || []
        ops.each do |method,op|
          count = op == "write" ? 2 : 1
          key = literal(args.first) if args.size == count
          entry = [node.location.start_offset,key,op] if key && op && node.location.start_line == node.location.end_line
          (node.location.start_line..node.location.end_line).each { |line| index[[line,method]] << entry }
        end
      end
      index
    end

    def dynamic_sites(source)
      index = {}
      YarvIndexSites.each_site(source) do |node,ops|
        loc = node.opening_loc
        ops.each do |method,op|
          index[[loc.start_line,loc.start_offset,method]] = [op,literal(node.arguments.arguments.first)]
        end
      end
      index
    end

    def bind_dynamic(row,index)
      op,literal_key = index.fetch(row.values_at("line","offset","method"))
      key = row.fetch("key")
      raise ArgumentError,"unsupported runtime key" unless key && (!literal_key || key == literal_key)
      raise ArgumentError,"invalid invocation" unless Integer === row["invocation"] && row["invocation"].positive?
      row["op"] = op
    end

    def bind(root,files,events,dynamic:false,generated:{})
      indexes = {}
      cells = []
      events.group_by { |e| e.values_at("example","object") }.each do |(example,object),rows|
        next unless rows.filter_map { |e| e["actor"] }.uniq.size > 1
        rows.each do |row|
          path = row["path"]
          raise ArgumentError,"untracked shared mutation" unless files.key?(path)
          if dynamic
            raise ArgumentError,"loaded source mismatch" unless row["file_sha256"] == files.fetch(path)
            index = indexes[path] ||= dynamic_sites(generated[path] || File.binread(File.join(root,path)).force_encoding(Encoding::UTF_8))
            bind_dynamic(row,index)
            next
          end
          index = indexes[path] ||= sites(File.join(root,path))
          hits = index[[row.fetch("line"),row.fetch("method")]]
          raise ArgumentError,"ambiguous or dynamic shared index" unless hits.one? && hits.first
          offset,key,op = hits.first
          raise ArgumentError,"unsupported array index" if row["container"] == "Array" && key.first != "integer"
          row.merge!("key"=>key,"offset"=>offset,"op"=>op)
        end
        if dynamic
          rows.group_by { |e| e["invocation"] }.each_value do |group|
            next if group.one? && %w[read write].include?(group.first["op"])
            unless group.map { |r| r["op"] } == %w[beginUpdate finishUpdate] &&
                   group.map { |r| r.values_at("actor","path","offset","key") }.uniq.one?
              raise ArgumentError,"incomplete or changed indexed update"
            end
          end
        end
        rows.group_by { |e| e["key"] }.each do |key,accesses|
          next unless accesses.map { |e| e["actor"] }.uniq.size > 1
          next unless accesses.any? { |e| e["op"] == "beginUpdate" }
          cells << {"example"=>example,"object"=>object,"key"=>key,"accesses"=>accesses,
                    "stale"=>stale_indices(accesses)}
        end
      end
      raise ArgumentError,"no shared indexed updates" if cells.empty?
      cells
    end

    def stale_indices(rows)
      pending = {}
      last_write = -1
      rows.each_index.select do |i|
        row = rows[i]
        actor = row.fetch("actor")
        case row.fetch("op")
        when "beginUpdate"
          pending[actor] = i
          false
        when "write","finishUpdate"
          stale = row["op"] == "finishUpdate" && pending.fetch(actor) < last_write
          pending.delete(actor)
          last_write = i
          stale
        else false
        end
      end
    end

    def proof(cells)
      raise ArgumentError if cells.empty?
      text = GenAudit.base("ObservedMemory") + "\nopen ObservedMemory\n"
      cells.each_with_index do |cell,i|
        sites = {}
        rows = cell.fetch("accesses")
        stale = cell.fetch("stale")
        raise ArgumentError unless stale.all? { |n| Integer === n && n >= 0 }
        events = rows.map do |row|
          actor,value,op = row.values_at("actor","value","op")
          raise ArgumentError,"unsupported access" unless Integer === actor && actor >= 0 &&
            Integer === value && %w[read write beginUpdate finishUpdate].include?(op)
          raise ArgumentError,"mismatched cell" unless row.values_at("example","object","key") == cell.values_at("example","object","key")
          site = sites[row.values_at("path","offset","invocation")] ||= sites.size
          "⟨#{actor},#{site},.#{op},(#{value})⟩"
        end
        text << "-- Cell SHA-256: #{Digest::SHA256.hexdigest(JSON.generate(cell))}\n"
        text << "theorem observedVersions#{i} : replay {} 0 [#{events.join(', ')}] = some [#{stale.join(',')}] := by rfl\n"
      end
      text
    end

    def analyze(root:,dir:,dynamic:false)
      result = {"status"=>"unknown","scope"=>"observed_indexed_updates","project_proof"=>"unknown"}
      result["scope"] = "instrumented_indexed_updates" if dynamic
      root = File.realpath(root)
      files = YarvLocks.sources(root)
      doc,code = GenRuntime.execute(root,"spec",observe_memory:dynamic ? :indexes : true)
      result.merge!("rspec_exit"=>code,"source_sha256"=>Digest::SHA256.hexdigest(JSON.generate(files)))
      raise ArgumentError,"source changed" unless files == YarvLocks.sources(root)
      raise ArgumentError,"incomplete observation" unless code == 0 && doc["complete"] &&
        doc.fetch("examples").values.all?("passed") &&
        doc.fetch("events").all? { |e| doc["examples"][e["example"]] == "passed" }
      generated,origins = dynamic ? YarvEvalOrigins.validate(root,files,doc) : [{},[]]
      if dynamic
        result["eval_origins"] = origins
        result["unobserved_eval_sites"] = YarvEvalOrigins.unobserved(root,files,generated,origins)
        unless origins.empty? && result["unobserved_eval_sites"].empty?
          candidates = YarvEvalCandidates.analyze(root:root,dir:dir,files:files,generated:generated,origins:origins)
          result["eval_candidates"] = candidates
          if candidates["sites"].any? { |row| row["reason"] == "observed_outside_model" }
            raise ArgumentError,"observed eval source outside static model"
          end
        end
      end
      cells = bind(root,files,doc["events"],dynamic:dynamic,generated:generated)
      cert = GenAudit.verify(dir,"memory.lean",proof(cells) + YarvEvalOrigins.proof(origins))
      result.merge!("cells"=>cells,"certificate"=>cert,"status"=>cert["status"])
      if cert["status"] == "proved"
        result["status"] = cells.any? { |cell| !cell["stale"].empty? } ? "refuted" : "observed"
        result["reason"] = "stale_indexed_update" if result["status"] == "refuted"
      end
      result
    rescue ArgumentError, KeyError, SystemCallError, JSON::ParserError => e
      result.merge("reason"=>e.message)
    end
  end
end
