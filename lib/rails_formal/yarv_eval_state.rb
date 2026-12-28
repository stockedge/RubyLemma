# frozen_string_literal: true
require_relative "gen_eval_scope"

module RailsFormal
  # Model a straight-line assignment prefix. The remaining control flow is
  # decoded separately, starting with an empty operand stack at the cut.
  class YarvEvalState < GenEvalScope
    attr_reader :inputs, :writes

    def self.assignment?(node)
      Prism::LocalVariableWriteNode === node || Prism::LocalVariableOperatorWriteNode === node
    end

    def initialize(seq,statements,types)
      @tables = [seq[10]]
      @types = types
      @lead = seq[11].fetch(:lead_num,0)
      @inputs = {}
      @initial = Array.new(seq[10].size)
      @slots = [@initial.dup]
      @lets,@writes,@depths,@budget = [],[],{},256
      reject if seq[10].size > 64 || statements.size > 64
      statements.each { |stmt| expr(stmt) }
      types.each do |name,type|
        pos = name.delete_prefix("x0_").to_i
        reject unless name == "x0_#{pos}" && pos < seq[10].size
        if type == "Bool"
          reject if pos >= @lead || @slots[0][pos]
          @inputs[name] = type
        else
          read(pos)
        end
      end
      @inputs = @inputs.sort_by { |name,_| name.delete_prefix("x0_").to_i }.to_h
      @cut = find_cut(seq,statements.last)
    end

    def read(pos)
      return if @slots[0].fetch(pos)
      reject if pos >= @lead
      input = "x0_#{pos}"
      @inputs[input] = "Int"
      @initial[pos] = @slots[0][pos] = input
    end

    def expr(node)
      if Prism::LocalVariableReadNode === node || self.class.assignment?(node)
        reject unless node.depth.zero?
        pos = @tables.first.index(node.name) || reject
        read(pos) unless Prism::LocalVariableWriteNode === node
        @writes << node.name.to_s if self.class.assignment?(node)
      end
      super
    end

    def find_cut(seq,last)
      ids = seq[4].fetch(:node_ids)
      ops = seq[13].grep(Array)
      ends = ops.each_index.select { |i| ids[i] == last.node_id && ops[i].first == :setlocal_WC_0 }
      reject unless ends.one? && ends.first < 256
      cut = ends.first+1
      slice = seq.dup
      slice[13] = ops.take(cut)
      normalized = self.class.normalize(slice) || reject
      @code = normalized.map { |op| instruction(*op) }
      cut
    end

    def suffix(seq)
      tail = seq.dup
      tail[4] = seq[4].merge(node_ids:seq[4].fetch(:node_ids).drop(@cut))
      count = 0
      tail[13] = seq[13].drop_while do |item|
        next false if count == @cut
        count += 1 if Array === item
        true
      end
      tail
    end

    def proof(index,argument_names)
      params = @inputs.map { |id,t| "(#{id} : #{t})" }.join(" ")
      values = @inputs.keys.join(" ")
      initial = @initial.map { |name| name ? "some #{name}" : "none" }.join(",")
      slots = @types.to_h do |id,t|
        pos = id.delete_prefix("x0_").to_i
        [id,t == "Bool" ? id : @slots[0].fetch(pos)]
      end
      reads = @types.filter_map do |id,t|
        next if t == "Bool"
        "  let #{id} ← (frame[#{id.delete_prefix('x0_')}]?).join"
      end
      after = slots.values.join(" ")
      args = argument_names.map { |id| slots.fetch(id) }.join(" ")
      <<~LEAN
        def initialWrites #{params} := EvalScope.run [#{@code.join(',')},.push 0,.leave] [[#{initial}]] []
        theorem writesAgreement #{params} :
            initialWrites #{values} = (#{@lets.join}some (0,#{frames})) := by rfl
        def stateResult #{params} : Option EvalBranch.Result := do
          let (_, [frame]) ← initialWrites #{values} | none
        #{reads.join("\n")}
          pure (callerResult #{@types.keys.join(" ")})
        theorem stateAgreement#{index} #{params} :
            stateResult #{values} = (#{@lets.join}some (if reachesEval #{after} then
              some ((evaluatedSite#{index} #{args}).1,(sourceTrace #{args}).2) else none)) := by
          unfold stateResult
          rw [writesAgreement]
          exact congrArg some (#{@lets.join}callerAgreement#{index} #{after})
      LEAN
    end
  end
end
