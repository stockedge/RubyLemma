# frozen_string_literal: true

require "digest"
require "json"
require "prism"

module RailsFormal
  # Extracts the bounded effect target fragment from the real Rails controller
  # with Prism.  This is deliberately a small, fail-closed recognizer: it only
  # admits the leave create/approve shapes used by rails_example and records
  # every effect with its source line.  It does not claim to parse arbitrary
  # Rails controllers.
  class EffectTargetExtractor
    class UnsupportedConstruct < ArgumentError; end

    attr_reader :path, :source

    def initialize(path)
      @path = File.expand_path(path)
      @source = File.read(@path, encoding: "utf-8")
    end

    def extract
      parsed = Prism.parse(@source, filepath: @path)
      raise UnsupportedConstruct, "controller has Prism syntax errors: #{parsed.errors.map(&:message).join('; ')}" unless parsed.success?

      controller = find_class(parsed.value, "RailsLeaveRequestsController")
      raise UnsupportedConstruct, "RailsLeaveRequestsController not found" unless controller

      methods = {}
      controller.body.body.each do |statement|
        next unless statement.is_a?(Prism::DefNode)

        methods[statement.name.to_s] = statement
      end
      %w[create approve].each do |name|
        raise UnsupportedConstruct, "controller method #{name} not found" unless methods.key?(name)
      end

      {
        "schema_version" => 1,
        "kind" => "rails_formal_effect_target_extraction",
        "source" => relative_path,
        "source_sha256" => Digest::SHA256.hexdigest(@source.gsub("\r\n", "\n")),
        "class" => "RailsLeaveRequestsController",
        "callbacks" => extract_callbacks(controller),
        "operations" => {
          "create" => extract_operation("create", methods.fetch("create")),
          "approve" => extract_operation("approve", methods.fetch("approve"))
        },
        "limitations" => [
          "Only the bounded leave create/approve method shape is recognized; other controllers fail closed.",
          "Model callbacks, association extensions, jobs, and arbitrary rescue handlers are recorded as boundaries, not lowered.",
          "The target AST preserves the existing Rails.EffectBridge target semantics: ordered reads/execs, guards, status returns, transaction and fuel."
        ]
      }
    end

    private

    def relative_path
      root = File.expand_path("../..", __dir__)
      path.start_with?(root) ? path.delete_prefix(root + File::SEPARATOR).tr("\\", "/") : path
    end

    def find_class(node, name)
      return nil unless node
      return node if node.is_a?(Prism::ClassNode) && node.constant_path.respond_to?(:name) && node.constant_path.name.to_s == name

      node.compact_child_nodes.each do |child|
        found = find_class(child, name)
        return found if found
      end
      nil
    end

    def extract_callbacks(controller)
      callbacks = []
      walk(controller) do |node|
        next unless node.is_a?(Prism::CallNode)
        next unless %i[before_action rescue_from].include?(node.name)

        callbacks << {
          "kind" => node.name == :before_action ? "callback" : "rescue",
          "construct" => node.slice,
          "line" => node.location.start_line,
          "classification" => node.name == :before_action ? "controller_boundary" : "response_classification"
        }
      end
      callbacks
    end

    def extract_operation(name, def_node)
      body = def_node.body
      raise UnsupportedConstruct, "#{name} has no body" unless body

      pre_effects = []
      transaction_effects = []
      guards = []
      returns = {}
      transaction_seen = false
      walk(body) do |node|
        if node.is_a?(Prism::LocalVariableWriteNode) && node.name == :response_status
          next if node.value.is_a?(Prism::NilNode)

          status = literal_status(node.value)
          raise UnsupportedConstruct, "unsupported dynamic response_status" unless status
          (returns["assignments"] ||= []) << status
        end
        next unless node.is_a?(Prism::IfNode) || node.is_a?(Prism::UnlessNode)
        if node.predicate.is_a?(Prism::CallNode) && node.predicate.name == :instance_of? &&
           node.predicate.receiver&.slice == "decision"
          unless node.is_a?(Prism::UnlessNode) && node.predicate.arguments&.arguments&.map(&:slice) == ["PaidLeave::LeaveDecision::Approved"]
            raise UnsupportedConstruct, "unsupported policy decision guard in #{name}"
          end
          returns["decision_guard"] = "unless_approved"
        end
        next unless node.predicate.is_a?(Prism::CallNode) && node.predicate.name == :leave_authorized?

        statement = node.statements&.body&.first
        denial = statement.arguments&.arguments&.first if statement.is_a?(Prism::ReturnNode)
        unless node.is_a?(Prism::UnlessNode) && denial.is_a?(Prism::CallNode) && denial.name == :head &&
               literal_status(denial.arguments&.arguments&.first) == 403
          raise UnsupportedConstruct, "unsupported authorization guard in #{name}"
        end
        returns["authorization_denial"] = 403
      end

      walk_ordered(body) do |node, inside_transaction, branch|
        next unless node.is_a?(Prism::CallNode)

        case node.name
        when :perform_later, :perform_now, :enqueue, :deliver_later, :deliver_now
          raise UnsupportedConstruct, "unsupported external effect #{node.name} in #{name}"
        when :transaction
          raise UnsupportedConstruct, "unsupported additional transaction" if transaction_seen
          transaction_seen = true
          guards << { "name" => "transaction", "line" => node.location.start_line,
                      "kind" => "transaction_boundary" }
        when :leave_authorized?
          guards << { "name" => "authorized", "line" => node.location.start_line, "kind" => "authorization" }
        when :approved?
          if inside_transaction
            guards << { "name" => "already_approved", "line" => node.location.start_line, "kind" => "idempotency" }
          end
        when :evaluate_leave_request
          guards << { "name" => "fits", "line" => node.location.start_line, "kind" => "policy" }
        when :head
          status = literal_status(node.arguments&.arguments&.first)
          returns["forbidden"] = status if status
        when :render
          status = keyword_status(node)
          returns[status_key(status)] = status if status
        else
          effect = classify_effect(node.name, node)
          next unless effect

          event = { "effect" => effect.to_s, "line" => node.location.start_line, "call" => node.name.to_s }
          event["branch"] = branch if branch
          (inside_transaction ? transaction_effects : pre_effects) << event
        end
      end
      raise UnsupportedConstruct, "#{name} has no recognized transaction" unless transaction_seen

      {
        "pre_effects" => pre_effects,
        "transaction_effects" => transaction_effects,
        "guards" => guards,
        "returns" => returns,
        "transaction" => true
      }
    end

    def walk_ordered(node, inside_transaction = false, branch = nil, &block)
      return unless node

      current = inside_transaction
      current_branch = branch
      if node.is_a?(Prism::CallNode) && node.name == :transaction
        current = true
        block.call(node, current, current_branch)
      else
        block.call(node, current, current_branch) if node.is_a?(Prism::CallNode)
      end
      if node.is_a?(Prism::IfNode)
        walk_ordered(node.predicate, current, current_branch, &block)
        walk_ordered(node.statements, current, branch_name(node.predicate), &block)
        walk_ordered(node.subsequent, current, current_branch, &block) if node.respond_to?(:subsequent)
        return
      end
      if node.is_a?(Prism::UnlessNode)
        walk_ordered(node.predicate, current, current_branch, &block)
        walk_ordered(node.statements, current, branch_name(node.predicate), &block)
        walk_ordered(node.subsequent, current, current_branch, &block) if node.respond_to?(:subsequent)
        return
      end
      node.compact_child_nodes.each { |child| walk_ordered(child, current, current_branch, &block) }
    end

    def branch_name(predicate)
      text = predicate.slice.to_s
      return "replay" if text.include?("approved?") && text.include?("request")
      return "replay" if text.include?("find_by") || text.match?(/\bkey\b/)
      return "already_approved" if text.include?("approved?")
      return "rejected" if text.include?("decision")
      return "other" if text.include?("idempotency") || text.include?("key")

      "condition_#{text.gsub(/\s+/, '_')[0, 40]}"
    end

    def walk(node, &block)
      return unless node

      block.call(node)
      node.compact_child_nodes.each { |child| walk(child, &block) }
    end

    def classify_effect(name, node)
      case name
      when :lock!
        receiver_name(node.receiver).include?("request") ? :request_read : :employee_read
      when :find_by
        receiver_name(node.receiver).include?("leave_request_records") ? :request_read : nil
      when :create!
        receiver_name(node.receiver).include?("leave_request_records") ? :request_insert : nil
      when :audit!
        :audit_insert
      when :update!
        receiver = receiver_name(node.receiver)
        return :employee_update if receiver.match?(/owner|employee/)
        return :request_update if receiver.include?("request")

        nil
      when :find
        receiver = receiver_name(node.receiver)
        return :employee_read if receiver.include?("EmployeeRecord")
        return :request_read if receiver.include?("LeaveRequestRecord")

        nil
      when :employee
        :employee_read
      else
        nil
      end
    end

    def receiver_name(node)
      return "" unless node

      node.respond_to?(:slice) ? node.slice : node.to_s
    end

    def literal_status(node)
      return nil unless node.is_a?(Prism::SymbolNode)

      case node.unescaped
      when "forbidden" then 403
      when "ok" then 200
      when "created" then 201
      when "unprocessable_entity" then 422
      when "bad_request" then 400
      when "not_found" then 404
      when "conflict" then 409
      when "unauthorized" then 401
      end
    end

    def keyword_status(node)
      arguments = node.arguments&.arguments || []
      hash = arguments.find { |argument| argument.is_a?(Prism::KeywordHashNode) }
      return nil unless hash

      pair = hash.elements.find do |element|
        element.is_a?(Prism::AssocNode) && element.key.is_a?(Prism::SymbolNode) && element.key.unescaped == "status"
      end
      return nil unless pair

      value = pair.value
      if value.is_a?(Prism::SymbolNode)
        literal_status(value)
      elsif value.is_a?(Prism::CallNode) && value.name == :to_sym
        literal_status(value.receiver)
      end
    end

    def status_key(status)
      { 403 => "forbidden", 200 => "ok", 201 => "created", 422 => "unprocessable", 400 => "bad_request",
        404 => "not_found", 409 => "conflict", 401 => "unauthorized" }.fetch(status, status.to_s)
    end
  end
end
