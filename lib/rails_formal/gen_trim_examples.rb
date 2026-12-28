# frozen_string_literal: true

module RailsFormal
  # Syntactic candidates only. Ruby dispatch and RSpec matcher semantics remain open.
  module GenTrimExamples
    module_function

    class Index
      def initialize
        @definitions = {}
        @groups = []
        @shared = {}
      end

      def add(program, path, sha)
        @resolved = nil
        nodes = program.statements.body
        register(nodes, nil, path)
        nodes.each do |group|
          next unless Prism::CallNode === group
          rspec = Prism::ConstantReadNode === group.receiver && group.receiver.name == :RSpec
          if rspec && %i[describe context].include?(group.name) && GenTrimExamples.block_call?(group)
            @groups << [group, path, sha]
          elsif rspec || !group.receiver
            GenTrimExamples.register_shared(@shared, group, path, sha)
          end
        end
      end

      def resolved
        return @resolved if @resolved
        uses_by_key = Hash.new { |hash,key| hash[key] = [] }
        @groups.each do |group, path, sha|
          described = GenTrimExamples.constant(group.arguments&.arguments&.first)
          GenTrimExamples.walk(group, described, shared: @shared, origin: [path,sha]) do |key,row|
            uses_by_key[key] << [path, sha, row]
          end
        end
        @resolved = uses_by_key.each_with_object({}.compare_by_identity) do |(key, uses), rows|
          node, file = @definitions[key]
          next unless node
          rows[node] = uses.map do |path, sha, row|
            path == file || row.key?("spec_path") ? row : row.merge("spec_path"=>path, "spec_sha256"=>sha)
          end
        end
      end

      def snapshot
        resolved_by_node = resolved
        snapshot = {}
        @definitions.each_value do |entry|
          next unless entry

          node, path = entry
          rows = resolved_by_node[node]
          next unless rows

          snapshot[[path, node.location.start_offset, node.location.end_offset]] = rows
        end
        raise ArgumentError unless snapshot.size == resolved_by_node.size
        snapshot
      end

      private

      def register(nodes, owner, path, in_class: false)
        nodes.each do |node|
          case node
          when Prism::ClassNode, Prism::ModuleNode
            next unless Prism::StatementsNode === node.body
            name = GenTrimExamples.constant(node.constant_path)
            next unless name
            name = "#{owner}::#{name}" if owner && !node.constant_path.slice.start_with?("::")
            register(node.body.body, name, path, in_class: Prism::ClassNode === node)
          when Prism::DefNode
            if owner && Prism::SelfNode === node.receiver
              kind = :class
            elsif node.receiver.nil? && (in_class || owner.nil?)
              kind = owner ? :instance : :top_level
            else
              next
            end
            key = [owner, kind, node.name]
            @definitions[key] = @definitions.key?(key) ? nil : [node, path]
          end
        end
      end
    end

    def constant(node)
      case node
      when Prism::ConstantReadNode then node.name.to_s
      when Prism::ConstantPathNode
        return node.name.to_s unless node.parent
        parent = constant(node.parent)
        "#{parent}::#{node.name}" if parent
      end
    end

    def block_call?(node)
      Prism::CallNode === node && !node.safe_navigation? && Prism::BlockNode === node.block &&
        Prism::StatementsNode === node.block.body
    end

    # Resolve lazy helpers at the example's scope, including declarations after it.
    def local_helpers(group)
      local = {}
      group.block.body.body.each do |node|
        next unless Prism::CallNode === node && !node.receiver && %i[let let! subject subject!].include?(node.name)
        args = node.arguments&.arguments || []
        subject = %i[subject subject!].include?(node.name)
        names = subject ? [:subject] : []
        if args.one? && (Prism::SymbolNode === args.first || Prism::StringNode === args.first)
          names << args.first.unescaped.to_sym
        elsif !subject || !args.empty?
          return
        end
        body = if %i[let subject].include?(node.name) && block_call?(node) &&
            !node.block.parameters && node.block.body.body.one?
          node.block.body.body.first
        end
        names.uniq.each { |name| local[name] = local.key?(name) ? nil : body }
      end
      local
    end

    def resolve(node, bindings)
      seen = {}
      while plain?(node) && node.variable_call? && bindings.key?(node.name)
        return if seen[node.name]
        return bindings[MEMO][node.name] if bindings[MEMO]&.key?(node.name)
        seen[node.name] = true
        node = bindings[node.name]
      end
      return bindings.fetch(IVARS, {})[node.name] if Prism::InstanceVariableReadNode === node
      bindings.fetch(node, node)
    end

    def required_names(block)
      params = block.parameters
      return [] unless params
      return unless Prism::BlockParametersNode === params && params.locals.empty?
      list = params.parameters
      return unless list && list.compact_child_nodes == list.requireds &&
        list.requireds.all? { |p| Prism::RequiredParameterNode === p }
      names = list.requireds.map(&:name)
      names if names.uniq == names
    end

    def parameter_reads(block, names)
      reads = {}
      unsafe = block.body.breadth_first_search do |node|
        if Prism::LocalVariableReadNode === node
          index = names.index(node.name)
          reads[node] = index if index
          false
        else
          node.type.to_s.start_with?("local_variable_") ||
            (Prism::BlockNode === node && !(node.locals & names).empty?) ||
            (Prism::CallNode === node && node.name == :each) ||
            %i[break_node next_node redo_node return_node def_node].include?(node.type)
        end
      end
      return if unsafe
      reads
    end

    # Bind the exact lexical reads, never same-named helpers outside the loop.
    def each_table(call, bindings, group:)
      return unless block_call?(call) && call.name == :each && !call.arguments &&
        Prism::ArrayNode === call.receiver && call.receiver.elements.size.between?(1, 96)
      block = call.block
      names = required_names(block)
      return if !names || names.empty?
      if group
        return unless block.body.body.all? do |stmt|
          (block_call?(stmt) && !stmt.receiver && %i[it specify example context describe].include?(stmt.name)) ||
            (plain?(stmt) && !stmt.receiver && INCLUDES.include?(stmt.name))
        end
      end

      reads = parameter_reads(block, names)
      return unless reads
      rows = call.receiver.elements.map do |element|
        cells = names.one? ? [element] : (element.elements if Prism::ArrayNode === element)
        return unless cells && cells.size == names.size && cells.none? { |cell| literal(cell).nil? }
        cells
      end
      rows.each_with_index do |cells, index|
        values = reads.transform_values { |position| cells.fetch(position) }
        yield bindings.merge(values), index
      end
    end

    SHARED = %i[shared_examples shared_examples_for shared_context].freeze
    INCLUDES = %i[include_examples it_behaves_like it_should_behave_like].freeze

    def shared_key(node)
      [node.type, node.unescaped] if Prism::SymbolNode === node || Prism::StringNode === node
    end

    def register_shared(registry, node, path, sha)
      return unless SHARED.include?(node.name)
      args = node.arguments&.arguments || []
      key = shared_key(args.first)
      return unless key
      valid = !registry.key?(key) && args.one? && block_call?(node)
      registry[key] = valid ? [node, path, sha] : nil
    end

    Expansion = Struct.new(:active, :visits)
    MAX_DEPTH = 16
    MAX_VISITS = 256

    def inclusion(call, bindings, shared, expansion, context:)
      throw :invalid_inclusion unless plain?(call)
      name, *values = call.arguments&.arguments || []
      definition, path, sha = shared[shared_key(name)]
      throw :invalid_inclusion unless definition && (definition.name == :shared_context) == context
      expansion.visits += 1
      throw :invalid_inclusion if expansion.visits > MAX_VISITS || expansion.active.size >= MAX_DEPTH ||
        expansion.active.include?(definition)
      block = definition.block
      names = required_names(block)
      throw :invalid_inclusion unless names && names.size == values.size
      values = values.map { |v| bindings.fetch(v, v) }
      throw :invalid_inclusion if values.any? { |v| literal(v).nil? }
      throw :invalid_inclusion if block.body.breadth_first_search do |node|
        Prism::CallNode === node && SHARED.include?(node.name)
      end
      reads = parameter_reads(block, names)
      throw :invalid_inclusion unless reads
      [definition, path, sha, reads.transform_values { |i| values.fetch(i) }]
    end

    CONTEXTS = Object.new.freeze

    HOOKS = Object.new.freeze
    CLOCK = Object.new.freeze
    OPERANDS = Object.new.freeze
    SOURCES = Object.new.freeze
    EVENTS = Object.new.freeze
    IVARS = Object.new.freeze
    ARITHMETIC = Object.new.freeze
    MEMO = Object.new.freeze
    CONDITIONS = Object.new.freeze
    LOGIC = Object.new.freeze
    # JSON null marks an unevaluated operand. A Ruby nil is a concrete value.
    RUBY_NIL = {"ruby_nil"=>true}.freeze
    LOGIC_OPS = {"&&"=>"both", "||"=>"either", "!"=>"negate",
                 "nil?"=>"isNil", "=="=>"same", "!="=>"different"}.freeze

    def truth(value)
      value != false && value != RUBY_NIL
    end
    COMPARISONS = {"<"=>"<", "<="=>"<=", ">"=>">", ">="=>">=", "=="=>"=", "!="=>"!="}.freeze

    def conditional?(node)
      Prism::IfNode === node || Prism::UnlessNode === node
    end

    def selected_body(node, values, bindings, steps, memo, depth)
      predicate = hook_operand(node.predicate, values, bindings, steps, memo, depth + 1)
      return if predicate.nil? || steps.size >= 128
      inverted = Prism::UnlessNode === node
      taken = inverted ? !truth(predicate) : truth(predicate)
      steps << [truth(predicate), inverted ? "unless" : "if", true, taken]
      return node.statements&.body || [] if taken
      other = inverted ? node.else_clause : node.subsequent
      return [other] if Prism::IfNode === other
      other&.statements&.body || []
    end

    def lazy_write?(node)
      Prism::InstanceVariableAndWriteNode === node || Prism::InstanceVariableOrWriteNode === node
    end

    def before_hook(call, origin)
      args = call.arguments&.arguments || []
      return unless args.empty? || (args.one? && Prism::SymbolNode === args.first &&
        %w[each example].include?(args.first.unescaped))
      return unless block_call?(call) && !call.block.parameters
      writes = call.block.body.body
      return unless writes.all? do |stmt|
        conditional?(stmt) || lazy_write?(stmt) || Prism::InstanceVariableWriteNode === stmt || Prism::InstanceVariableOperatorWriteNode === stmt
      end
      [writes, {"path"=>origin.first, "sha256"=>origin.last, "line"=>call.location.start_line}]
    end

    def calculate(left, op, right, steps)
      return unless Integer === left && Integer === right && steps.size < 128
      result = case op
               when :< then left < right
               when :<= then left <= right
               when :> then left > right
               when :>= then left >= right
               when :== then left == right
               when :!= then left != right
               when :+ then left + right
               when :- then left - right
               when :* then left * right
               else return
               end
      return if Integer === result && result.abs.bit_length > 256
      steps << [left, op.to_s, right, result]
      result
    end

    def short_circuit(left, conjunction, steps)
      return if left.nil?

      needed = conjunction ? truth(left) : !truth(left)
      right = yield if needed
      return if (needed && right.nil?) || steps.size >= 128

      result = needed ? right : left
      steps << [left, conjunction ? "&&" : "||", right, result]
      result
    end

    class HookSteps < Array
      attr_reader :operands, :stack, :helpers, :clock, :store

      def initialize
        super
        @stack = []
        @helpers = {}
        @operands = []
        @store = HookStore.new
        @clock = []
      end

      def scalar(value)
        stack << ["scalar", value]
        value
      end

      def read(values, name)
        value = values[name]
        stack << ["read", values.events.length - 1]
        value
      end

      def <<(step)
        clock << store.events.length
        branch = %w[if unless].include?(step[1])
        operands << stack.pop(branch || step[2].nil? ? 1 : 2)
        stack << step unless branch
        super
      end
    end

    def hook_operand(node, values, bindings, steps, memo, depth = 0)
      return if depth > 32
      return steps.scalar(RUBY_NIL) if Prism::NilNode === node
      return steps.read(values, node.name) if Prism::InstanceVariableReadNode === node
      if plain?(node) && node.variable_call? && bindings.key?(node.name)
        if memo.key?(node.name)
          steps.stack << steps.helpers[node.name]
          return memo[node.name]
        end
        memo[node.name] = nil
        memo[node.name] = hook_operand(bindings[node.name], values, bindings, steps, memo, depth + 1)
        steps.helpers[node.name] = steps.stack.last
        return memo[node.name]
      end
      node = bindings.fetch(node, node)
      if conditional?(node)
        body = selected_body(node, values, bindings, steps, memo, depth)
        return unless body&.one?
        return hook_operand(body.first, values, bindings, steps, memo, depth + 1)
      end
      if Prism::ParenthesesNode === node
        return unless Prism::StatementsNode === node.body && node.body.body.one?
        return hook_operand(node.body.body.first, values, bindings, steps, memo, depth + 1)
      end
      if Prism::AndNode === node || Prism::OrNode === node
        left = hook_operand(node.left, values, bindings, steps, memo, depth + 1)
        return short_circuit(left, Prism::AndNode === node, steps) do
          hook_operand(node.right, values, bindings, steps, memo, depth + 1)
        end
      end
      if plain?(node) && %i[! nil?].include?(node.name) && node.receiver && !node.arguments
        operand = hook_operand(node.receiver, values, bindings, steps, memo, depth + 1)
        return if operand.nil? || steps.size >= 128
        result = node.name == :! ? !truth(operand) : operand == RUBY_NIL
        steps << [operand, node.name.to_s, nil, result]
        return result
      end
      return steps.scalar(literal(node)) unless plain?(node) && node.receiver && %i[+ - * < <= > >= == !=].include?(node.name) &&
        node.arguments&.arguments&.one?
      left = hook_operand(node.receiver, values, bindings, steps, memo, depth + 1)
      return if left.nil?
      right = hook_operand(node.arguments.arguments.first, values, bindings, steps, memo, depth + 1)
      if %i[== !=].include?(node.name) && !(Integer === left && Integer === right)
        return if right.nil? || steps.size >= 128
        result = node.name == :== ? left == right : left != right
        steps << [left, node.name.to_s, right, result]
        return result
      end
      calculate(left, node.name, right, steps)
    end

    # Parent hooks see the final example's helpers. Replay copies in registration order.
    class HookStore < Hash
      attr_reader :events, :sources

      def initialize
        super
        @sources = []
        @events = []
      end

      def [](name)
        value = super
        @events << [name.to_s, value, nil] unless value.nil?
        value
      end

      def []=(name, value)
        @events << [name.to_s, fetch(name, nil), value]
        super
      end
    end

    def hook_values(hooks, bindings, steps, memo)
      values = steps.store
      hooks.each do |writes, _|
        return unless hook_statements(writes, values, bindings, steps, memo, 0)
      end
      values
    end

    def hook_statements(writes, values, bindings, steps, memo, depth)
      return if depth > 32
      writes.each do |write|
        if conditional?(write)
          body = selected_body(write, values, bindings, steps, memo, depth)
          return unless body && hook_statements(body, values, bindings, steps, memo, depth + 1)
          next
        end
        first_step = steps.length
        if lazy_write?(write)
          assigned = false
          value = short_circuit(steps.read(values, write.name), Prism::InstanceVariableAndWriteNode === write, steps) do
            assigned = true
            hook_operand(write.value, values, bindings, steps, memo)
          end
          if !assigned && !value.nil?
            steps.stack.pop
            next
          end
        else
          return unless Prism::InstanceVariableWriteNode === write || Prism::InstanceVariableOperatorWriteNode === write
          compound = Prism::InstanceVariableOperatorWriteNode === write
          left = steps.read(values, write.name) if compound
          value = hook_operand(write.value, values, bindings, steps, memo)
          if compound
            value = calculate(left, write.binary_operator, value, steps)
          end
        end
        return if value.nil?
        # Conditional selection ends with an if/unless marker before the chosen arm.
        if steps.length > first_step && !%w[if unless].include?(steps.last[1])
          values.sources << steps.last
        elsif Prism::InstanceVariableReadNode === write.value
          values.sources << ["read", values.events.length - 1]
        else
          values.sources << ["scalar", value]
        end
        steps.stack.pop
        values[write.name] = value
      end
      true
    end

    def import_contexts(group, inherited, shared, origin, state, contexts, hooks)
      local = local_helpers(group)
      throw :invalid_inclusion unless local
      group.block.body.body.each do |call|
        next unless Prism::CallNode === call && !call.receiver
        if call.name == :before
          hook = before_hook(call, origin)
          throw :invalid_inclusion if !hook && !state.active.empty?
          hooks << hook
        elsif %i[prepend_before append_before around let! subject!].include?(call.name)
          hooks << nil
        end
        next unless call.name == :include_context
        definition, path, sha, locals = inclusion(call, inherited, shared, state, context: true)
        throw :invalid_inclusion unless definition.block.body.body.all? do |stmt|
          Prism::CallNode === stmt && !stmt.receiver && %i[let subject include_context before].include?(stmt.name)
        end
        contexts << {"path"=>path, "sha256"=>sha, "line"=>definition.location.start_line,
          "include_path"=>origin.first, "include_sha256"=>origin.last, "include_line"=>call.location.start_line}
        state.active << definition
        imported = import_contexts(definition, locals, shared, [path,sha], state, contexts, hooks)
        state.active.pop
        local.merge!(imported) { |_key, _old, _new| nil }
      end
      inherited.merge(local)
    end

    def group_bindings(group, inherited, shared, origin)
      catch(:invalid_inclusion) do
        contexts = inherited.fetch(CONTEXTS, []).dup
        hooks = inherited.fetch(HOOKS, []).dup
        bindings = import_contexts(group, inherited, shared, origin, Expansion.new([], 0), contexts, hooks)
        bindings.delete(CLOCK)
        bindings.delete(OPERANDS)
        bindings.delete(SOURCES)
        bindings.delete(EVENTS)
        bindings.delete(IVARS)
        bindings.delete(ARITHMETIC)
        bindings.delete(CONDITIONS)
        bindings.delete(LOGIC)
        bindings.delete(MEMO)
        unless hooks.empty?
          bindings[HOOKS] = hooks
          steps = HookSteps.new
          memo = {}
          values = hook_values(hooks, bindings, steps, memo) if hooks.all?
          bindings[MEMO] = memo if values && !memo.empty?
          if values
            logic, rest = steps.partition do |left, op, right, _|
              LOGIC_OPS.key?(op) && !(%w[== !=].include?(op) && Integer === left && Integer === right)
            end
            bindings[LOGIC] = logic unless logic.empty?
            arithmetic, conditions = rest.partition { |step| %w[+ - *].include?(step[1]) }
            bindings[ARITHMETIC] = arithmetic unless arithmetic.empty?
            bindings[CONDITIONS] = conditions unless conditions.empty?
            references = {}.compare_by_identity
            {"hook_logic"=>logic, "hook_conditions"=>conditions, "hook_arithmetic"=>arithmetic}.each do |kind, list|
              list.each_with_index { |step, i| references[step] = [kind, i] }
            end
            bindings[CLOCK] = steps.clock
            bindings[OPERANDS] = steps.each_with_index.map do |step, i|
              [references.fetch(step), steps.operands.fetch(i).map { |src| references.fetch(src, src) }]
            end
            bindings[SOURCES] = values.sources.map { |source| references.fetch(source, source) }
            bindings[EVENTS] = values.events
            bindings[IVARS] = values.to_h
          end
        end
        bindings[CONTEXTS] = contexts unless contexts.empty?
        bindings
      end
    end

    # Publish a root inclusion only after every nested inclusion has resolved.
    def expand_shared(call, described, bindings, shared, origin, expansion, &emit)
      unless expansion
        pending = []
        catch(:invalid_inclusion) do
          expand_shared(call, described, bindings, shared, origin, Expansion.new([], 0)) do |key,row|
            pending << [key,row]
          end
          pending.each { |key,row| emit.call(key,row) }
        end
        return
      end

      definition, path, sha, locals = inclusion(call, bindings, shared, expansion, context: false)
      scope = bindings.merge(locals)
      edge = {"path"=>origin.first, "sha256"=>origin.last, "line"=>call.location.start_line}
      expansion.active << definition
      walk(definition, described, scope, shared: shared, origin: [path,sha], expansion: expansion) do |key,row|
        emit.call(key, row.merge("spec_path"=>row.fetch("spec_path",path), "spec_sha256"=>row.fetch("spec_sha256",sha),
          "include_path"=>origin.first, "include_sha256"=>origin.last, "include_line"=>call.location.start_line,
          "include_chain"=>[edge] + row.fetch("include_chain", [])))
      end
      expansion.active.pop
    end

    def walk(group, described, inherited = {}, shared: {}, origin: [], expansion: nil, &emit)
      local = {}
      group.block.body.body.each do |stmt|
        register_shared(local, stmt, *origin) if Prism::CallNode === stmt && !stmt.receiver && !origin.empty?
      end
      shared = shared.merge(local) unless local.empty?
      bindings = group_bindings(group, inherited, shared, origin)
      throw :invalid_inclusion if expansion && !bindings
      return unless bindings
      group.block.body.body.each do |example|
        if Prism::CallNode === example && !example.receiver && INCLUDES.include?(example.name)
          expand_shared(example, described, bindings, shared, origin, expansion, &emit)
          next
        end
        next unless block_call?(example)
        if example.receiver
          each_table(example, bindings, group: true) do |scope, index|
            walk(example, described, scope, shared: shared, origin: origin, expansion: expansion) { |key,row| emit.call(key, row.merge("iteration"=>index)) }
          end
          next
        end
        case example.name
        when :describe, :context
          first = example.arguments&.arguments&.first
          owner = first.nil? || Prism::StringNode === first ? described : constant(first)
          walk(example, owner, bindings, shared: shared, origin: origin, expansion: expansion, &emit)
        when :it, :specify, :example
          if bindings[IVARS] && example.block.body.breadth_first_search { |node|
              (node.type.to_s.start_with?("instance_variable_") && !(Prism::InstanceVariableReadNode === node)) ||
                (Prism::CallNode === node && %i[instance_variable_set remove_instance_variable].include?(node.name))
            }
            next
          end
          example.block.body.body.each do |stmt|
            if block_call?(stmt) && stmt.name == :each
              each_table(stmt, bindings, group: false) do |scope, index|
                stmt.block.body.body.each do |item|
                  collect(item, described, scope) { |key,row| emit.call(key, row.merge("iteration"=>index)) }
                end
              end
            else
              collect(stmt, described, bindings, &emit)
            end
          end
        end
      end
    end

    def plain?(node)
      Prism::CallNode === node && !node.block && !node.safe_navigation?
    end

    def unary?(node, name)
      plain?(node) && !node.receiver && node.name == name && node.arguments&.arguments&.one?
    end

    def literal(node)
      case node
      when Integer, TrueClass, FalseClass then node
      when Prism::IntegerNode then node.value if node.value.abs.bit_length <= 256
      when Prism::TrueNode then true
      when Prism::FalseNode then false
      end
    end

    def collect(stmt, described, bindings)
      return unless plain?(stmt) && %i[to not_to to_not].include?(stmt.name)
      return unless stmt.arguments&.arguments&.one?
      return if bindings.key?(:eq)
      if unary?(stmt.receiver, :expect)
        return if bindings.key?(:expect)
        expression = stmt.receiver.arguments.arguments.first
      elsif plain?(stmt.receiver) && stmt.receiver.variable_call? && stmt.receiver.name == :is_expected
        return if bindings.key?(:is_expected)
        expression = bindings[:subject]
      else
        return
      end
      matcher = stmt.arguments.arguments.first
      return unless unary?(matcher, :eq)
      expected = literal(resolve(matcher.arguments.arguments.first, bindings))
      actual = resolve(expression, bindings)
      return unless Integer === expected && plain?(actual)
      receiver = resolve(actual.receiver, bindings)
      return if actual.receiver && !receiver
      kind = receiver ? :class : :top_level
      if receiver
        if plain?(receiver) && receiver.name == :new && !receiver.arguments
          kind = :instance
          receiver = resolve(receiver.receiver, bindings)
          return unless receiver
        end
        owner = constant(receiver)
        if plain?(receiver) && receiver.variable_call? && receiver.name == :described_class
          owner = described
        end
        return unless owner
      end
      inputs = (actual.arguments&.arguments || []).map { |arg| literal(resolve(arg, bindings)) }
      return if inputs.include?(nil)
      row = {
        "line" => stmt.location.start_line, "inputs" => inputs, "expected" => expected,
        "positive" => stmt.name == :to
      }
      if bindings[EVENTS]
        row["hook_clock"] = bindings.fetch(CLOCK)
        row["hook_operands"] = bindings.fetch(OPERANDS)
        row["hook_sources"] = bindings.fetch(SOURCES)
        row["hook_events"] = bindings[EVENTS]
        row["hook_final"] = bindings.fetch(IVARS).transform_keys(&:to_s)
        row["hook_inputs"] = (actual.arguments&.arguments || []).map do |arg|
          arg.name.to_s if Prism::InstanceVariableReadNode === arg
        end
      end
      row["hook_logic"] = bindings[LOGIC] if bindings[LOGIC]
      row["hook_conditions"] = bindings[CONDITIONS] if bindings[CONDITIONS]
      row["hook_arithmetic"] = bindings[ARITHMETIC] if bindings[ARITHMETIC]
      row["before_hooks"] = bindings[HOOKS].map(&:last) if bindings[IVARS]
      row["contexts"] = bindings[CONTEXTS] if bindings.key?(CONTEXTS)
      yield [owner, kind, actual.name], row
    end

    LOGIC_MODEL = <<~LEAN
      namespace TrimHookLogic
      inductive Value where
        | num (n : Int)
        | flag (b : Bool)
        | rubyNil
        deriving DecidableEq
      inductive Op where
        | both | either | negate | isNil | same | different
      def truth : Value -> Bool
        | .num _ => true
        | .flag b => b
        | .rubyNil => false
      def needs (op : Op) (x : Value) : Bool :=
        match op with
        | .both => truth x
        | .either => !(truth x)
        | .negate | .isNil => false
        | .same | .different => true
      def step (op : Op) (x : Value) (rhs : Option Value) : Option Value :=
        if needs op x then rhs.map fun y =>
          match op with
          | .same => .flag (decide (x = y))
          | .different => .flag (!(decide (x = y)))
          | _ => y
        else if rhs.isSome then none
        else match op with
          | .isNil => some (.flag (decide (x = .rubyNil)))
          | .negate => some (.flag (!(truth x)))
          | _ => some x
      theorem rhsPresence (op : Op) (x y : Value) (rhs : Option Value)
          (h : step op x rhs = some y) : rhs.isSome = needs op x := by
        cases rhs <;> cases hn : needs op x <;> simp [step, hn] at *
      theorem nilNotSkipped : Not (some Value.rubyNil = none) := by decide
      end TrimHookLogic
    LEAN

    def lean_scalar(value)
      return ".rubyNil" if value == RUBY_NIL
      case value
      when Integer then "(.num (#{value}))"
      when TrueClass, FalseClass then "(.flag #{value})"
      else raise ArgumentError
      end
    end

    STORE_MODEL = <<~LEAN
      namespace TrimHookLogic
      def lookup (key : Nat) (state : List (Nat × Value)) : Option Value :=
        (state.find? fun entry => entry.1 == key).map Prod.snd

      def replay (events : List (Nat × Option Value × Option Value)) :
          Option (List (Nat × Value)) :=
        events.foldlM
          (fun state event =>
            let (key, previous, next) := event
            if lookup key state = previous then
              match next with
              | none => if previous.isSome then some state else none
              | some value =>
                  some ((key, value) :: state.filter (fun entry => entry.1 != key))
            else
              none)
          []

      def validate (events : List (Nat × Option Value × Option Value))
          (expected : List (Nat × Value)) : Bool :=
        match replay events with
        | none => false
        | some actual =>
            actual.length == expected.length &&
              actual.all (fun entry => decide (lookup entry.1 expected = some entry.2))
      end TrimHookLogic
    LEAN

    def store_claim(row, index)
      keys = {}
      key = ->(name) { keys[name] ||= keys.size }
      opt = ->(v) { v.nil? ? "none" : "some #{lean_scalar(v)}" }
      events = row.fetch("hook_events").map do |name, old, value|
        "(#{key.call(name)}, #{opt.call(old)}, #{opt.call(value)})"
      end
      final = row.fetch("hook_final").map { |name, v| "(#{key.call(name)}, #{lean_scalar(v)})" }
      row.fetch("hook_inputs").each_with_index do |name, i|
        next unless name
        events << "(#{key.call(name)}, some #{lean_scalar(row.fetch('inputs').fetch(i))}, none)"
      end
      "theorem trimStore#{index} : TrimHookLogic.validate [#{events.join(', ')}] [#{final.join(', ')}] = true := by decide"
    end

    ORDER_MODEL = <<~'LEAN'
      namespace TrimHookLogic
      def ordered (limit lower : Nat) : List Nat -> Bool
        | [] => true
        | head :: tail =>
          decide (lower <= head) && decide (head <= limit) && ordered limit head tail

      theorem orderedBound (limit lower head : Nat) (tail : List Nat)
          (h : ordered limit lower (head :: tail) = true) :
          lower <= head /\ head <= limit := by
        simp only [ordered, Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.1
      end TrimHookLogic
    LEAN

    # An operation at count c follows event c-1 and precedes event c.
    def order_claim(row, index)
      links = row.fetch("hook_operands", [])
      clock = row.fetch("hook_clock", [])
      return unless Array === clock && clock.size == links.size &&
        clock.all? { |count| Integer === count && count >= 0 }
      positions = {}
      bounds = []
      links.each_with_index do |(target, sources), i|
        sources.each do |source|
          case source.first
          when "scalar" then next
          when "read" then bounds << [source.last + 1, clock[i]]
          else bounds << [positions.fetch(source) + 1, i]
          end
        end
        positions[target] = i
      end
      writes = row.fetch("hook_sources").each
      events = row.fetch("hook_events")
      events.each_with_index do |(_, _, value), i|
        next if value.nil?
        source = writes.next
        next if source.first == "scalar"
        count = source.first == "read" ? source.last + 1 : clock.fetch(positions.fetch(source))
        bounds << [count, i]
      end
      pairs = bounds.map { |a, b| "(#{a}, #{b})" }.join(", ")
      "theorem trimOrder#{index} : TrimHookLogic.ordered #{events.size} 0 [#{clock.join(', ')}] = true " \
        "∧ ([#{pairs}] : List (Nat × Nat)).all (fun p => decide (p.1 <= p.2)) = true := by decide"
    rescue KeyError
      nil
    end

    def operand_claim(row, index)
      pending = {}
      %w[hook_arithmetic hook_logic hook_conditions].each do |kind|
        row.fetch(kind, []).each_with_index { |step, i| pending[[kind, i]] = step }
      end
      links = row.fetch("hook_operands", [])
      return unless Array === links && links.size == pending.size
      results = {}
      actual = []
      expected = []
      links.each do |target, sources|
        step = pending.delete(target)
        return unless step && Array === sources
        left, op, right, result = step
        branch = %w[if unless].include?(op)
        inputs = branch || right.nil? ? [left] : [left, right]
        return unless sources.size == inputs.size
        sources.each_with_index do |src, i|
          return unless Array === src && src.size == 2
          kind, ref = src
          value = case kind
                  when "read"
                    return unless Integer === ref && ref >= 0
                    event = row.fetch("hook_events")[ref]
                    return unless event && event[2].nil?
                    event[1]
                  when "scalar" then ref
                  else results.fetch(src)
                  end
          actual << lean_scalar(inputs[i])
          term = lean_scalar(value)
          expected << (branch ? "(.flag (TrimHookLogic.truth #{term}))" : term)
        end
        results[target] = result unless branch
      end
      "theorem trimOperands#{index} : ([#{actual.join(', ')}] : List TrimHookLogic.Value) = [#{expected.join(', ')}] := by decide"
    rescue ArgumentError, KeyError
      nil
    end

    def write_claim(row, index)
      sources = row["hook_sources"]
      return unless Array === sources
      writes = []
      results = []
      row.fetch("hook_events").each_with_index do |(_, _, value), position|
        next if value.nil?
        source = sources[writes.length]
        return unless Array === source && source.length == 2
        kind, ref = source
        return unless kind == "scalar" || (Integer === ref && ref >= 0)
        case kind
        when "scalar"
          result = ref
        when "read"
          return unless ref == position - 1
          _, result, updated = row["hook_events"][ref]
          return unless updated.nil?
        when "hook_logic", "hook_arithmetic", "hook_conditions"
          step = row.fetch(kind, [])[ref]
          return unless Array === step && step.size == 4 && !%w[if unless].include?(step[1])
          result = step.last
        else
          return
        end
        writes << lean_scalar(value)
        results << lean_scalar(result)
      end
      return unless sources.size == writes.size
      "theorem trimWrites#{index} : ([#{writes.join(', ')}] : List TrimHookLogic.Value) = [#{results.join(', ')}] := by decide"
    rescue ArgumentError
      nil
    end

    def check_examples(builder, rows, source, dir, key)
      rows.each_with_index.map do |row, index|
        result = row.merge("dispatch" => "unknown", "status" => "unknown",
          "model_status" => "unknown", "scope" => "literal_trim_return")
        if %w[before_hooks hook_events hook_final hook_inputs hook_sources hook_operands hook_clock].any? { |k| row.key?(k) }
          unless Array === row["hook_events"] && Hash === row["hook_final"] &&
              Array === row["hook_inputs"] && row["hook_inputs"].size == row.fetch("inputs").size
            next result.merge("reason" => "incomplete_hook_store")
          end
        end
        args = builder.return_arguments(row.fetch("inputs"))
        next result.merge("reason" => "argument_mismatch") unless args
        call = "(trimReturn #{args.join(' ')})"
        value = "(#{row.fetch('expected')} : Int)"
        claim = row["positive"] ? "#{call} = some #{value}" :
          "#{call}.any (fun v => decide (v != #{value})) = true"
        theorem = "trimExpectation#{index}"
        checks = row.fetch("hook_arithmetic", []).each_with_index.map do |(left, op, right, value), step|
          raise ArgumentError unless [left,right,value].all? { |v| Integer === v } && %w[+ - *].include?(op)
          "theorem trimHook#{index}_#{step} : (#{left} : Int) #{op} (#{right}) = (#{value}) := by decide"
        end
        row.fetch("hook_conditions", []).each_with_index do |(left, op, right, value), step|
          raise ArgumentError unless [true,false].include?(value)
          if %w[if unless].include?(op)
            raise ArgumentError unless [true,false].include?(left) && right == true
            expr = op == "unless" ? "(!#{left})" : left.to_s
          else
            raise ArgumentError unless Integer === left && Integer === right && COMPARISONS.key?(op)
            expr = "decide ((#{left} : Int) #{COMPARISONS.fetch(op)} (#{right}))"
          end
          checks << "theorem trimCondition#{index}_#{step} : #{expr} = #{value} := by decide"
        end
        checks << LOGIC_MODEL if row.key?("hook_logic") || row.key?("hook_events")
        if row.key?("hook_events")
          writes = write_claim(row, index)
          next result.merge("reason" => "incomplete_hook_sources") unless writes
          operands = operand_claim(row, index)
          next result.merge("reason" => "incomplete_hook_operands") unless operands
          order = order_claim(row, index)
          next result.merge("reason" => "incomplete_hook_order") unless order
          checks << STORE_MODEL << store_claim(row, index) << writes << operands << ORDER_MODEL << order
        end
        if row.key?("hook_logic")
          row["hook_logic"].each_with_index do |(left,op,right,value), step|
            rhs = right.nil? ? "none" : "(some #{lean_scalar(right)})"
            checks << "theorem trimLogic#{index}_#{step} : TrimHookLogic.step .#{LOGIC_OPS.fetch(op)} " \
              "#{lean_scalar(left)} #{rhs} = some #{lean_scalar(value)} := by decide"
          end
        end
        text = "#{source}\n#{checks.join("\n")}\ntheorem #{theorem} : #{claim} := by decide\n"
        proof = GenAudit.verify(dir, "trim_expectation_#{key}_#{index}.lean", text)
        result.merge("proof" => proof, "model_status" => proof.fetch("status"), "theorem" => theorem)
      end
    end
  end
end
