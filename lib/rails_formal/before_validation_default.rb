# frozen_string_literal: true

require "prism"
require "digest"

module RailsFormal
  module BeforeValidationDefault
    module_function

    # Recognize only a single `self.attribute ||= literal` assignment on an
    # unconditional before-validation callback over a string, integer, or boolean column.
    def recover(model, callback)
      return unless callback.kind == :before
      conditions = %i[@if @unless].flat_map { |name| Array(callback.instance_variable_get(name)) }
      return unless conditions.empty?

      filter = callback.filter
      return unless filter.is_a?(Proc) || filter.is_a?(Symbol)

      executable = filter.is_a?(Symbol) ? model.instance_method(filter) : filter
      file, line = executable.source_location
      return unless file && File.file?(file)

      parsed = Prism.parse_file(file)
      return unless parsed.success?

      nodes = []
      stack = [parsed.value]
      until stack.empty?
        node = stack.pop
        if filter.is_a?(Proc)
          nodes << node if node.is_a?(Prism::BlockNode) && node.location.start_line == line
        elsif node.is_a?(Prism::DefNode) && node.name == filter && node.location.start_line == line
          nodes << node
        end
        stack.concat(node.compact_child_nodes)
      end
      return unless nodes.one? && !nodes.first.parameters

      body = nodes.first.body
      statements = body.is_a?(Prism::StatementsNode) ? body.body : []
      return unless statements.one?

      assignment = statements.first
      return unless assignment.is_a?(Prism::CallOrWriteNode) && assignment.operator == "||=" &&
                    assignment.receiver.is_a?(Prism::SelfNode)

      attribute = assignment.read_name.to_s
      default = assignment.value
      column_type = model.columns_hash[attribute]&.type
      kind, value = case [column_type, default]
                    in [:string | :text, Prism::StringNode] then ["default_if_nil", default.unescaped]
                    in [:integer, Prism::IntegerNode] then ["default_if_nil", default.value]
                    in [:boolean, Prism::TrueNode] then ["default_if_falsey", true]
                    in [:boolean, Prism::FalseNode] then ["default_if_falsey", false]
                    else return
                    end

      lean_source = File.expand_path("../../Rails/ModelValidation.lean", __dir__)
      formal_definition, formal_theorems = if column_type == :integer
                                             ["integerDefaultAfterCast",
                                              %w[integer_cast_nil_uses_default integer_cast_blank_uses_default
                                                 integer_cast_invalid_string_is_zero integer_cast_boolean_values
                                                 integer_cast_container_uses_default]]
                                           elsif %i[string text].include?(column_type)
                                             ["stringDefaultAfterCast",
                                              %w[string_cast_nil_uses_default string_cast_empty_is_preserved
                                                 string_cast_boolean_and_containers]]
                                           elsif kind == "default_if_nil"
                                             ["defaultIfNil", %w[nil_default_is_used non_nil_value_bypasses_default
                                                                  integer_default_preserves_zero integer_default_preserves_negative
                                                                  string_default_preserves_empty]]
                                           else
                                             ["defaultIfFalsey", %w[boolean_default_replaces_nil
                                                                     boolean_default_replaces_false
                                                                     boolean_default_preserves_true
                                                                     boolean_default_falsey_truth_table]]
                                           end
      { "kind" => kind, "attribute" => attribute, "value" => value,
        "callback" => filter.to_s, "source" => { "file" => File.basename(file), "line" => line },
        "formal_model" => { "module" => "Rails.ModelValidation", "definition" => formal_definition,
                            "theorems" => formal_theorems,
                            "source_sha256" => Digest::SHA256.file(lean_source).hexdigest } }
    rescue LoadError, SystemCallError, NameError
      nil
    end
  end
end
