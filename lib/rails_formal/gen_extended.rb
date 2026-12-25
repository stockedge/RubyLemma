# frozen_string_literal: true

require_relative "gen_satisfy"
require_relative "gen_logical"
require_relative "gen_message"
require_relative "gen_effect_matcher"
require_relative "gen_compound"
require_relative "gen_effect_tree"
require_relative "gen_ordered"

module RailsFormal
  # Called only after the ordinary execution and direct-statement guards.
  module GenExtended
    module_function

    def decode(node, statements)
      receiver = node.receiver
      return if node.safe_navigation? || receiver.safe_navigation?
      args = node.arguments&.arguments
      return unless args&.one? && !node.block && Prism::CallNode === args.first

      matcher = args.first
      return if node.name != :to && GenLogical::OPS.key?(matcher.name)
      if Prism::BlockNode === receiver.block
        action = block_action(receiver)
        effects = action && block_effects(receiver, matcher, node.name == :to)
        return unless effects
        op = operation(action)
        return unless op
        return effects.map do |effect|
          input = op["input"].dup
          input << effect["before"] if effect.key?("before")
          effect.slice("expected", "relation").merge("interpretation"=>"effect_constraint",
            "input"=>input, "target"=>op["target"] + effect.fetch("suffix"))
        end
      end

      values = receiver.arguments&.arguments
      return unless values&.one? && !receiver.block
      if (predicate = GenSatisfy.decode(matcher) || GenLogical.decode(matcher))
        op = predicate && operation(values.first)
        return op && op.merge("predicate"=>predicate, "relation"=>"predicate", "interpretation"=>"output_predicate")
      end
      return unless Prism::ConstantReadNode === values.first || Prism::ConstantPathNode === values.first

      message = GenMessage.decode(statements) || GenOrdered.group(statements)&.at(statements.index(node))
      return unless message && message["line"] == node.location.start_line
      message.merge("interpretation"=>"message_constraint",
        "message_lines"=>statements.flat_map { |st| (st.location.start_line..st.location.end_line).to_a })
    end

    def block_effects(receiver, matcher, positive)
      return unless block_action(receiver)
      effects = GenCompound.decode(matcher, positive: positive)
      effects ||= GenEffectTree.decode(matcher) if positive
      return unless effects
      return effects unless job_wrapper?(block_body(receiver))
      effects.map { |e| e.merge("suffix"=>"#perform_enqueued_jobs" + e.fetch("suffix")) }
    end

    def job_wrapper?(action)
      action&.name == :perform_enqueued_jobs && !action.receiver
    end

    def block_action(receiver)
      action = block_body(receiver)
      return action unless job_wrapper?(action)
      block_body(action)
    end

    def block_body(receiver)
      block = receiver.block
      return unless Prism::BlockNode === block && block.parameters.nil? && !receiver.arguments
      body = block.body
      return unless Prism::StatementsNode === body && body.body.one? && Prism::CallNode === body.body.first
      body.body.first
    end

    def operation(action)
      return unless Prism::CallNode === action && !action.block && !action.safe_navigation?
      return unless Prism::ConstantReadNode === action.receiver || Prism::ConstantPathNode === action.receiver
      operation = RSpecExpectationExtractor.extract_operation(action)
      args = operation.fetch("args")
      return unless operation["all_args_literal"] && args.all? { |x| Gen01.literal_primitive?(x) }
      return if operation["receiver"].to_s.empty?
      {"target"=>"#{operation['receiver']}.#{operation['method']}", "input"=>args.dup}
    end
  end
end
