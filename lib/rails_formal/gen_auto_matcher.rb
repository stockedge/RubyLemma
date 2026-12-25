# frozen_string_literal: true
require_relative "gen_satisfy"

require_relative "gen_matcher_dsl"
module RailsFormal
  module GenAutoMatcher
    module_function

    def parameters(block,locals:false)
      return [] unless block.parameters
      bp = block.parameters
      return unless Prism::BlockParametersNode === bp && (locals || bp.locals.empty?)
      params = bp.parameters
      return unless params && params.compact_child_nodes == params.requireds &&
                    params.requireds.all? { |p| Prism::RequiredParameterNode === p }
      params.requireds.map { |p| p.name.to_s }
    end

    def decode(node, name, args, location, body: :match, runtime: nil)
      return unless Prism::CallNode === node && node.name == :define && !node.safe_navigation? &&
                    Prism::ConstantPathNode === node.receiver && node.receiver.slice == "RSpec::Matchers"
      keys = node.arguments&.arguments
      return unless keys&.one? && Prism::SymbolNode === keys.first && keys.first.unescaped == name.to_s
      block = node.block
      return unless Prism::BlockNode === block
      names = parameters(block)
      return unless names && names.uniq.size == args.size && names.size == args.size
      bodies,_ = GenMatcherDsl.bodies(block, helpers: true)
      match = bodies&.find { |call| call.name == body }
      return unless match
      inner = match.block
      return unless Prism::BlockNode === inner
      loc = inner.location
      return unless [loc.start_line, loc.start_column, loc.end_line, loc.end_column] == location
      actual = GenMatcherDsl.numbered?(inner) ? ["_1"] : parameters(inner,locals:true)
      return unless actual&.one? && !names.include?(actual.first)
      return unless (names & inner.locals.map(&:to_s)).empty?
      bindings = names.zip(args).to_h
      definitions = block.body.body.grep(Prism::DefNode)
      unless definitions.empty?
        return unless runtime && definitions.size <= 32
        helpers = {}
        definitions.each do |definition|
          key = definition.name
          return if helpers.key?(key) || definition.receiver
          params = definition.parameters
          required = params ? params.requireds : []
          return if params && params.compact_child_nodes != required
          return unless required.all? { |p| Prism::RequiredParameterNode === p }
          formals = required.map { |p| p.name.to_s }
          return unless formals.uniq == formals && loaded_helper?(definition,*runtime)
          helpers[key] = [formals, definition.body]
        end
        bindings[:helpers] = helpers
        bindings[:fuel] = [128]
      end
      GenSatisfy.with_statements(inner.body,actual.first,bindings)
    end

    def loaded_helper?(definition,matcher,source,path)
      owner = matcher.singleton_class
      method = owner.instance_method(definition.name)
      return unless method.owner.equal?(owner) && !method.super_method && method.source_location.first == path
      live = RubyVM::InstructionSequence.of(method).to_a
      loc = definition.location
      live[9] == :method && live[4][:code_location] == [loc.start_line,loc.start_column,loc.end_line,loc.end_column] &&
        same_body?(source,path,live)
    end

    # Source coordinates alone survive an edit such as == to !=. Match
    # the live block against the exact bytes used for predicate extraction.
    def same_body?(source,path,live)
      pending = [RubyVM::InstructionSequence.compile(source,path,File.expand_path(path))]
      matches = []
      until pending.empty?
        pending.pop.each_child do |child|
          pending << child
          next unless child.first_lineno == live[8]
          body = child.to_a
          matches << body if body[9] == live[9] && body[4][:code_location] == live[4][:code_location]
        end
      end
      matches.one? && matches.first[10..13] == live[10..13]
    end

    def predicate(matcher,negative:false)
      return unless defined?(RubyVM::InstructionSequence) && matcher.instance_variable_get(:@chained_method_clauses) == []
      args = matcher.expected_as_array
      return unless args.all?(Integer)
      custom = negative && matcher.respond_to?(:does_not_match?)
      method = matcher.method(custom ? :does_not_match? : :matches?).super_method
      return unless method && method.owner.equal?(matcher.singleton_class.instance_variable_get(:@user_method_defs))
      path, = method.source_location
      return unless path && File.file?(path)
      live = RubyVM::InstructionSequence.of(method).to_a
      location = live[4][:code_location]
      source = File.binread(path)
      return unless same_body?(source,path,live)
      result = Prism.parse(source)
      return unless result.success?
      result.value.statements.body.each do |node|
        tree = decode(node, matcher.name, args, location,runtime:[matcher,source,path],body:custom ? :match_when_negated : :match)
        next unless tree
        # The assertion retains the original verb, so a negative assertion
        # tests this stored predicate for false.
        return custom ? {"op"=>"not","args"=>[tree]} : tree
      end
      nil
    rescue StandardError,SyntaxError
      nil
    end
  end
end
