# frozen_string_literal: true

require_relative "gen_trim_branch"

module RailsFormal
  class GenTrimFlow < GenTrimBranch
    def prefix_execution(...)
      original = @method
      return unless original.body&.body&.last.equal?(@call)
      prefix = original.body.body[0...-1]
      return unless prefix.any? { |node| flow_statement?(node) }

      catch(:unsupported) do
        rewritten = prefix.map { |node| assignment(node) }
        # Keep the original ISeq unmodified so it can be replayed.
        @method = original.copy(
          body: original.body.copy(body: rewritten + [@call])
        )
        super
      end
    ensure
      @method = original
    end

    private

    def flow_statement?(node)
      conditional?(node)
    end

    def conditional?(node)
      node.is_a?(Prism::IfNode)
    end

    # Reduce earlier choices inside dependent comparisons before VM replay.
    def state_proof(proof)
      result = super
      @conditions.each_index.drop(1).each do |i|
        previous = i.times.map { |j| "hc#{j}" }.join(", ")
        step = "by_cases hc#{i} : #{@conditions[i]} <;> "
        result.sub!(step) { step + "(try simp only [#{previous}, ite_true, ite_false] at hc#{i}) <;> " }
      end
      result
    end

    def assignment(node)
      return node if node.is_a?(Prism::LocalVariableWriteNode) && node.depth.zero?

      unless node.is_a?(Prism::IfNode) &&
             node.statements &&
             node.subsequent.is_a?(Prism::ElseNode) &&
             node.subsequent.statements
        reject
      end

      yes_nodes = node.statements.body
      no_nodes = node.subsequent.statements.body
      reject unless yes_nodes.length == 1 && no_nodes.length == 1

      yes = assignment(yes_nodes.first)
      no = assignment(no_nodes.first)
      reject unless yes.name == no.name

      value = node.copy(
        statements: node.statements.copy(body: [yes.value]),
        subsequent: node.subsequent.copy(
          statements: node.subsequent.statements.copy(body: [no.value])
        )
      )
      yes.copy(value: value)
    end
  end
end
