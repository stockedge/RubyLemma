# frozen_string_literal: true

require_relative "gen_trim_flow"

module RailsFormal
  class GenTrimMerge < GenTrimFlow
    MERGE_DEPTH_LIMIT = 6

    def prefix_execution(...)
      @branches = {}.compare_by_identity
      super
    end

    private

    def conditional?(node)
      super ||
        node.is_a?(Prism::UnlessNode) ||
        (node.is_a?(Prism::CaseNode) && node.predicate.nil?)
    end

    def subsequent_arm(node)
      node.is_a?(Prism::UnlessNode) ? node.else_clause : node.subsequent
    end

    def grouped?(node)
      node.is_a?(Prism::BeginNode) || node.is_a?(Prism::ParenthesesNode)
    end

    def group_body(node)
      if node.is_a?(Prism::BeginNode)
        reject if node.rescue_clause || node.else_clause || node.ensure_clause
        node.statements
      else
        reject unless node.body.is_a?(Prism::StatementsNode)
        node.body
      end
    end

    def structured?(node)
      conditional?(node) || grouped?(node)
    end

    def flow_statement?(node)
      super || grouped?(node) || (node.is_a?(Prism::LocalVariableWriteNode) && structured?(node.value))
    end

    def assignment(node)
      node = local_write(node)
      if node.is_a?(Prism::LocalVariableWriteNode) && structured?(node.value)
        reject unless node.depth.zero?
        @branches[node.value] = node.name
        return node
      end
      return super unless structured?(node)

      write = first_write(node)
      reject unless write

      # The parent traverses writes. Evaluate the whole conditional once at this
      # position, preserving the original instruction sequence for replay.
      @branches[node] = nil
      write.copy(value: node)
    end

    def first_write(node, depth = 0)
      reject if depth > MERGE_DEPTH_LIMIT

      if node.is_a?(Prism::CaseNode)
        node.conditions.each do |clause|
          reject unless clause.is_a?(Prism::WhenNode)

          write = first_write(clause, depth + 1)
          return write if write
        end

        return first_write(node.else_clause, depth + 1) if node.else_clause
        return
      end

      statements = grouped?(node) ? group_body(node) : node.statements
      statements&.body&.each do |stmt|
        stmt = local_write(stmt)
        case stmt
        when Prism::LocalVariableWriteNode
          return stmt if stmt.depth.zero?
        when Prism::IfNode, Prism::UnlessNode, Prism::CaseNode, Prism::BeginNode, Prism::ParenthesesNode
          write = first_write(stmt, depth + 1)
          return write if write
        end
      end

      subsequent = conditional?(node) ? subsequent_arm(node) : nil
      return unless subsequent

      first_write(subsequent, depth + 1)
    end

    def values(node)
      return merge_branch(node, 0, @branches.fetch(node)) if @branches.key?(node)

      super
    end

    def bind(name, term)
      return @updated = term if Hash === term

      super
    end

    def merge_branch(node, depth = 0, target = nil)
      return merge_case(node, depth, target) if node.is_a?(Prism::CaseNode)

      reject if depth > MERGE_DEPTH_LIMIT

      tick
      return run_arm(group_body(node), depth + 1, target) if grouped?(node)

      subsequent = subsequent_arm(node)
      reject unless subsequent.nil? || subsequent.is_a?(Prism::ElseNode) || conditional?(subsequent)

      cond = condition(node.predicate)
      @conditions << cond unless @conditions.include?(cond)

      yes = run_arm(node.statements, depth + 1, target)
      no = if conditional?(subsequent)
        merge_branch(subsequent, depth + 1, target)
      else
        run_arm(subsequent&.statements, depth + 1, target)
      end

      yes, no = no, yes if node.is_a?(Prism::UnlessNode)

      merge_states(cond, yes, no)
    end

    def merge_case(node, depth, target)
      reject if depth > MERGE_DEPTH_LIMIT
      clauses = case_clauses(node)

      no = run_arm(node.else_clause&.statements, depth + 1, target)
      clauses.reverse_each do |cond, statements|
        yes = run_arm(statements, depth + 1, target)
        no = merge_states(cond, yes, no)
      end
      no
    end

    def merge_states(cond, yes, no)
      (yes.keys | no.keys).to_h do |name|
        left = yes.fetch(name) { initial(name) }
        right = no.fetch(name) { initial(name) }
        [name, left == right ? left : "(if #{cond} then #{left} else #{right})"]
      end.tap do |result|
        reject if result.any? { |_, term| term.bytesize > 8192 }
      end
    end

    def run_arm(statements, depth, target)
      old = @updated
      @updated = old.dup
      nodes = statements&.body || []
      reject if target && nodes.empty?
      # Evaluate the final expression after all earlier writes in this arm.
      (target ? nodes[0...-1] : nodes).each do |stmt|
        stmt = local_write(stmt)
        case stmt
        when Prism::LocalVariableWriteNode
          reject unless stmt.depth.zero?
          if structured?(stmt.value)
            @updated = merge_branch(stmt.value, depth, stmt.name)
          else
            bind(stmt.name, number(stmt.value))
          end
        when Prism::IfNode, Prism::UnlessNode, Prism::CaseNode, Prism::BeginNode, Prism::ParenthesesNode
          @updated = merge_branch(stmt, depth)
        else
          reject
        end
      end
      if target
        if structured?(nodes.last)
          @updated = merge_branch(nodes.last, depth, target)
        else
          bind(target, number(nodes.last))
        end
      end
      @updated
    ensure
      @updated = old
    end

    def initial(name)
      reject unless @params.include?(name)

      type, id = @inputs[name.to_s] ||= [:int, "v#{@inputs.size}"]
      reject unless type == :int

      id
    end
  end
end
