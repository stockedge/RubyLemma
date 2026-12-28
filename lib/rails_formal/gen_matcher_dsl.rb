# frozen_string_literal: true
module RailsFormal
  module GenMatcherDsl
    module_function

    def bodies(outer, helpers: false)
      return unless Prism::BlockNode === outer && Prism::StatementsNode === outer.body
      calls = outer.body.body
      calls = calls.reject { |c| Prism::DefNode === c } if helpers
      return unless calls.all? { |c| Prism::CallNode === c && !c.receiver && !c.arguments && Prism::BlockNode === c.block }
      hooks,bodies = calls.partition { |c| %i[description failure_message failure_message_when_negated].include?(c.name) }
      return unless hooks.map(&:name).uniq.size == hooks.size
      return unless [%i[match],%i[match match_when_negated]].include?(bodies.map(&:name).sort)
      [bodies,hooks.map { |c| c.name.to_s }]
    end

    # Only a single block-local next, with no alternative or side effects.
    def early_exit(node)
      inverted = Prism::UnlessNode === node
      return unless inverted || Prism::IfNode === node
      return if inverted ? node.else_clause : node.subsequent
      return unless node.statements&.body&.one?
      exit_node = node.statements.body.first
      return unless Prism::NextNode === exit_node && exit_node.arguments&.arguments&.one?
      [node.predicate,exit_node.arguments.arguments.first,inverted]
    end

    def terminal_value(node)
      return unless Prism::StatementsNode === node

      statements = node.body
      return if statements.empty?

      terminal = statements.last
      return if Prism::BreakNode === terminal || Prism::ReturnNode === terminal

      if Prism::NextNode === terminal
        arguments = terminal.arguments&.arguments
        return unless arguments&.one?
        expression = arguments.first
        return if Prism::SplatNode === expression
        expression
      else
        terminal
      end
    end

    def numbered?(block)
      Prism::NumberedParametersNode === block.parameters &&
        block.parameters.maximum == 1 && block.locals.include?(:_1)
    end
  end
end
