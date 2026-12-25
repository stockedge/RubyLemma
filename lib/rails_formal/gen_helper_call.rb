# frozen_string_literal: true
require_relative "gen_source_audit"
require_relative "gen_helper_observation"

module RailsFormal
  # Supplemental Lean input only. No audit status or dispatch claim.
  class GenHelperCall < GenSourceAudit
    def generate(source,audit:nil,path:nil)
      sites = []
      parsed = Prism.parse(source)
      raise ArgumentError, "invalid Ruby" unless parsed.success?
      @methods = {}
      index_methods(RubyVM::InstructionSequence.compile(source))
      edges = []
      blocks = []
      terms = []
      parsed.value.statements.body.grep(Prism::CallNode).each do |node|
        next unless node.name == :define && node.receiver&.slice == "RSpec::Matchers" && !node.safe_navigation?
        next unless node.arguments&.arguments&.one? && Prism::SymbolNode === node.arguments.arguments.first
        block = node.block
        hooks, = GenMatcherDsl.bodies(block,helpers:true)
        next unless hooks
        defs = block.body.body.grep(Prism::DefNode)
        next unless defs.map(&:name).uniq.size == defs.size
        resolved = {}
        nested = {}
        defs.each do |caller|
          edge = compose(caller,defs,terms.size)
          next unless edge
          edges << [node.arguments.arguments.first.unescaped,caller.name.to_s,edge.first.to_s]
          resolved[caller.name] = terms.size
          nested[caller.name] = edge[2]
          terms << edge[1]
        end
        hooks.each do |hook|
          result = block_call(block,hook.block,defs,resolved,blocks.size)
          next unless result
          blocks << [node.arguments.arguments.first.unescaped,hook.name.to_s,result.first.to_s]
          terms << result[1]
          chain = [result[2]]
          chain << nested.fetch(result.first) if result[3]
          sites << {name:blocks.last.first, method:hook.name == :match ? "matches?" : "does_not_match?",
                    id:GenMatcherTranslation.identity(matcher_sequence(hook.block)), chain:chain,
                    index:blocks.size-1, helper:resolved[result.first], captures:matcher_sequence(block)[10].size}
        end
      end
      models = %w[GenRuby GenLocals GenHelper].map do |name|
        File.read(File.expand_path("../../Rails/#{name}.lean",__dir__),encoding:"UTF-8").sub(/\Aimport Rails\.\w+/,"")
      end
      observed = audit.nil? ? [] : GenHelperObservation.collect(source,path,audit,sites,terms)
      {edges:edges, blocks:blocks, observations:observed, lean:(models + ["open GenLocals GenHelper"] + terms).join("\n")}
    end

    private

    def index_methods(iseq)
      iseq.each_child do |child|
        seq = child.to_a
        loc = seq[4][:code_location]
        @methods[loc] = seq if seq[9] == :method
        @methods[loc + [:block]] = seq if seq[9] == :block
        index_methods(child)
      end
    end

    def sequence(node)
      return unless node && !node.receiver && Prism::StatementsNode === node.body
      loc = node.location
      seq = @methods[[loc.start_line,loc.start_column,loc.end_line,loc.end_column]]
      return unless seq && seq[12].empty? && seq[5] == node.name.to_s && node.locals == seq[10]
      p = node.parameters
      return unless p && p.compact_child_nodes == p.requireds && p.requireds.all?(Prism::RequiredParameterNode)
      n = p.requireds.size
      seq if n.positive? && seq[11] == {lead_num:n} && seq[10].uniq == seq[10] &&
        seq[10].take(n) == p.requireds.map(&:name)
    end

    def integer_body(target,body,slots)
      if target.body.body.one?
        value = expression(target.body.body.first,target.locals)
        instructions = local_instructions(body)
        return unless value && instructions.pop == [:leave] && target.locals.size == slots.size
        decoded = local_ops(instructions,body)
        return unless decoded
        pair = [["locals",[],value], decoded]
      else
        pair = local_translation(target,body)
      end
      return unless pair && pair.first.first == "locals" && pair.first.last.first != "predicate"
      pair
    end

    def call_site(call,body,slots)
      {name:call.name.to_s, line:call.location.start_line, slots:slots,
       id:GenMatcherTranslation.identity(body)}
    end

    def block_call(outer,inner,defs,resolved,i)
      return unless Prism::StatementsNode === inner.body
      seq = matcher_sequence(inner)
      actual = block_names(inner,seq,locals:true)
      captures = block_names(outer,matcher_sequence(outer))
      return unless actual&.one? && captures && (seq[10] & captures).empty?
      first,last = inner.body.body
      case inner.body.body.size
      when 1
        return unless seq[10] == actual
        call = first
      when 2
        return unless Prism::LocalVariableWriteNode === first && first.depth.zero? && seq[10] == actual + [first.name]
        call = first.value
      else return
      end
      return unless Prism::CallNode === call && !call.receiver && !call.block
      target = defs.find { |d| d.name == call.name }
      body = sequence(target)
      return unless body && call.arguments&.arguments&.size == body[11][:lead_num]
      # Flat environment: inner locals first, followed by outer parameters.
      names = seq[10] + captures
      slots = call.arguments.arguments.map do |a|
        return unless Prism::LocalVariableReadNode === a
        return unless (a.depth == 0 && actual.include?(a.name)) || (a.depth == 1 && captures.include?(a.name))
        names.index(a.name)
      end
      code = local_instructions(seq)
      return unless code.shift == [:putself] && code.pop == [:leave]
      loads = code.shift(slots.size).map do |op|
        return unless Array === op && op.size == 2 && Integer === op.last
        case op.first
        when :getlocal_WC_0
          return unless op.last == seq[10].size + 2
          0
        when :getlocal_WC_1
          return unless op.last.between?(3,captures.size+2)
          names.size + 2 - op.last
        else return
        end
      end
      return unless code.shift == [:opt_send_without_block,{mid:call.name,flag:20,orig_argc:slots.size}]
      unless last
        j = resolved[call.name]
        return unless j && code.empty?
        return [call.name, <<~LEAN, call_site(call,body,slots), true]
          def blockRun#{i} := relay #{loads.inspect} helperCode#{j}
          theorem matcherBlock#{i} (env : Env) : blockRun#{i} env =
              some (env, (helperSpec#{j} (frame ((#{slots.inspect} : List Nat).map env))).2) := by
            exact relay_preserves #{slots.inspect} helperCode#{j} helperSpec#{j} helperCall#{j} env
        LEAN
      end
      return unless Prism::CallNode === last && !last.block && !last.safe_navigation? && last.arguments&.arguments&.one?
      ref = last.receiver
      return unless Prism::LocalVariableReadNode === ref && ref.depth.zero? && ref.name == first.name
      cmp = GenBranch::SOURCE[last.name]
      rhs = expression(last.arguments.arguments.first,seq[10])
      pair = integer_body(target,body,slots)
      tail = local_ops(code,seq)
      return unless cmp && rhs && pair && tail
      [call.name, <<~LEAN, call_site(call,body,slots), false]
        def blockBody#{i} : Program := #{GenLocals.program(pair.first)}
        def blockRun#{i} := runCall #{loads.inspect} [#{GenLocals.instructions(pair.last).join(", ")}]
              [#{GenLocals.instructions(tail).join(", ")}]
        theorem matcherBlock#{i} (env : Env) : blockRun#{i} env =
            some (stored #{slots.inspect} blockBody#{i} 1 #{GenLocals.expr(rhs)} .#{cmp} env) := by
          exact stored_preserves #{slots.inspect} blockBody#{i} 1 #{GenLocals.expr(rhs)} .#{cmp} env
      LEAN
    rescue KeyError, ArgumentError
      nil
    end

    def compose(caller,defs,i)
      seq = sequence(caller)
      return unless seq && caller.body.body.one? && seq[10].size == seq[11][:lead_num]
      pred = caller.body.body.first
      return unless Prism::CallNode === pred && !pred.block && !pred.safe_navigation? && pred.arguments&.arguments&.one?
      cmp = GenBranch::SOURCE[pred.name]
      rhs = expression(pred.arguments.arguments.first,caller.locals)
      call = pred.receiver
      return unless cmp && rhs && Prism::CallNode === call && !call.receiver && !call.block
      target = defs.find { |d| d.name == call.name }
      body = sequence(target)
      return unless body && target != caller && call.arguments&.arguments&.size == body[11][:lead_num]
      slots = call.arguments.arguments.map do |a|
        return unless Prism::LocalVariableReadNode === a && a.depth.zero?
        caller.locals.index(a.name) || (return nil)
      end
      pair = integer_body(target,body,slots)
      return unless pair
      code = local_instructions(seq)
      return unless code.shift == [:putself] && code.pop == [:leave]
      loads = code.shift(slots.size)
      return unless code.shift == [:opt_send_without_block,{mid:call.name,flag:20,orig_argc:slots.size}]
      ops = local_ops(loads,seq)
      return unless ops && ops.all? { |op| op.first == "load" }
      tail = local_ops(code,seq)
      return unless tail && tail.last&.first == "compare"
      [call.name, <<~LEAN, call_site(call,body,slots)]
        def callee#{i} : Program := #{GenLocals.program(pair.first)}
        def helperCode#{i} := runCall #{ops.map(&:last).inspect} [#{GenLocals.instructions(pair.last).join(", ")}]
              [#{GenLocals.instructions(tail).join(", ")}]
        def helperSpec#{i} := sourceCall #{slots.inspect} callee#{i} #{GenLocals.expr(rhs)} .#{cmp}
        theorem helperCall#{i} (env : Env) : helperCode#{i} env = some (helperSpec#{i} env) := by
          exact call_preserves #{slots.inspect} callee#{i} #{GenLocals.expr(rhs)} .#{cmp} env
      LEAN
    rescue ArgumentError, KeyError
      nil
    end
  end
end
