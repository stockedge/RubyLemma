# frozen_string_literal: true

module RailsFormal
  # A block has its own local table, like an eval frame. This is a
  # conditional translation check, never evidence that Kernel#eval ran.
  class GenEvalStatic < GenEvalScope
    attr_reader :equation

    def self.analyze(scan,runtime,dir)
      observed = Hash.new { |h,k| h[k] = [] }
      Array(runtime&.fetch("events")).each do |event|
        caller = event["caller"]
        next unless caller && caller["method"] == "eval"
        key = caller.values_at("path","sha256","line","node_id") + [event["sha256"]]
        observed[key] << event.dig("eval_scope","instruction_sha256")
      end
      cache = {}
      scan.eval_scopes.flat_map do |key,(outer,choices,explicit,_,_)|
        choices.map do |sha,text|
          row = {"path"=>key[0],"source_sha256"=>key[1],"line"=>key[2],"node_id"=>key[3],
            "candidate_sha256"=>sha,"scope"=>"synthetic_integer_block","status"=>"unknown",
            "model_status"=>"unknown","instruction_comparison"=>"unobserved"}
          seen = observed[key + [sha]]
          row["instruction_comparison"] = "unavailable" unless seen.empty?
          compiler = new
          result = catch(:invalid_scope) do
            if String === explicit
              {"reason"=>"external_binding"}
            else
              compiler.compile_candidate(outer,text,explicit,dir,cache)
            end
          end
          row["model_status"] = result.delete("status") || "unknown"
          row.merge!(result)
          yield key,sha,compiler.equation if block_given? && row["model_status"] == "proved"
          if row["instruction_sha256"] && !seen.empty? && seen.none?(&:nil?)
            row["instruction_comparison"] = seen.all?(row["instruction_sha256"]) ? "matched" : "different"
          end
          row
        end
      end
    end

    def compile_candidate(outer,text,explicit,dir,cache)
      reject("candidate_limit") if text.bytesize > 16384
      names = outer.flatten.uniq
      reject("unsupported_layout") unless names.all? { |n| n.to_s.match?(/\A[a-z_][a-zA-Z0-9_]*\z/) }
      parsed = Prism.parse(text,scopes:outer.reverse + [[]])
      reject unless parsed.success? && parsed.value.locals.size + names.size <= 64
      reads = {}
      pending = [parsed.value]
      512.times do
        node = pending.pop
        break unless node
        case node
        when Prism::LocalVariableReadNode, Prism::LocalVariableOperatorWriteNode
          reads[node.name] = true if node.depth.positive?
        end
        pending.concat(node.compact_child_nodes)
      end
      reject("candidate_limit") unless pending.empty?
      payload = {"inner"=>self.class.layout(parsed.value.locals),"explicit"=>explicit,
                 "integer"=>names.map { |name| reads.key?(name) }}
      # Check the source grammar before interpolating it into a compile-only wrapper.
      prepare(outer,text,payload)
      @lets = []
      @budget = 256
      parsed.value.statements.body.each { |stmt| expr(stmt) }
      source = "proc {\n#{text}\n}"
      outer.each do |table|
        params = table.empty? ? "" : "|; #{table.join(',')}|"
        source = "proc { #{params}\n#{source}\n}"
      end
      seq = RubyVM::InstructionSequence.compile(source)
      (outer.reverse + [parsed.value.locals]).each do |table|
        children = []
        seq.each_child { |child| children << child }
        reject("unexpected_children") unless children.one?
        seq = children.first
        body = seq.to_a
        reject("frame_mismatch") unless body[9] == :block && body[10] == table && body[12].empty?
      end
      body = seq.to_a
      reject("unsupported_instructions") if body[13].size > 256
      payload["code"] = self.class.normalize(body) || reject("unsupported_instructions")
      result = validate(outer,text,payload,dir,cache,prefix:"eval_candidate") do |run,expected|
        variables = {}
        outer.each_with_index do |table,d|
          table.each_with_index do |name,i|
            variables[name.to_s] ||= "x#{d}_#{i}" if reads[name]
          end
        end
        @equation = [variables,run,expected]
      end
      result.merge("integer_inputs"=>names.select { |n| reads[n] }.map(&:to_s),
                   "instruction_sha256"=>self.class.instruction_digest(payload))
    rescue SyntaxError,ArgumentError,EncodingError,IndexError,KeyError,SystemStackError
      reject("unsupported_candidate")
    end
  end
end
