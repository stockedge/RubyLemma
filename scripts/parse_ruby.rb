#!/usr/bin/env ruby
# frozen_string_literal: true

# Front end of `lean_ruby import-ruby`: parses a Ruby source file with Prism and an RBS file with
# the RBS parser, and prints both as one JSON document on stdout.
#
# This script decides nothing about which Ruby is supported. It serialises every syntax node it
# sees (node type, line/column, children), so `LeanRuby/RubyImport/ParsePrism.lean` is the only
# place that accepts or rejects constructs, and it rejects with the node's line and column.
# Only syntax errors are reported here, with exit status 2.
#
#   ruby scripts/parse_ruby.rb --source paid_leave.rb --rbs paid_leave.rbs

require "json"
require "optparse"
require "prism"
require "rbs"

# Prism fields that carry positions or internal ids rather than program structure.
IGNORED_NODE_KEYS = %i[node_id location].freeze

def serialize_node_value(value)
  case value
  when Prism::Node then serialize_node(value)
  when Array then value.map { |element| serialize_node_value(element) }
  when Symbol then value.to_s
  when String, Integer, true, false, nil then value
  # Float literals (also NaN/Infinity, which JSON cannot hold) and anything else Prism may add: the
  # importer rejects the node by its type, so the exact value does not matter, only that parsing
  # reaches that rejection instead of crashing here.
  else value.to_s
  end
end

def serialize_node(node)
  fields = node.deconstruct_keys(nil).reject do |key, _|
    IGNORED_NODE_KEYS.include?(key) || key.to_s.end_with?("_loc")
  end
  serialized = { "type" => node.type.to_s, "line" => node.location.start_line, "column" => node.location.start_column }
  fields.each { |key, value| serialized[key.to_s] = serialize_node_value(value) }
  # Prism keeps regexp options outside the ordinary deconstructed fields. Preserve them so the
  # Lean importer can reject case/encoding modifiers instead of silently treating them as literals.
  serialized["options"] = node.options if node.is_a?(Prism::RegularExpressionNode)
  # `a&.b` returns nil on a nil receiver; the flag is not among the node's fields.
  serialized["safe_navigation"] = true if node.is_a?(Prism::CallNode) && node.safe_navigation?
  serialized["operator"] = node.exclude_end? ? "..." : ".." if node.is_a?(Prism::RangeNode)
  serialized
end

def serialize_rbs_type(type)
  case type
  when RBS::Types::ClassInstance
    { "k" => "instance", "name" => type.name.to_s.delete_prefix("::"), "args" => type.args.map { |arg| serialize_rbs_type(arg) } }
  when RBS::Types::Bases::Bool
    { "k" => "bool" }
  when RBS::Types::Bases::Void
    { "k" => "void" }
  when RBS::Types::Optional
    { "k" => "optional", "inner" => serialize_rbs_type(type.type) }
  when RBS::Types::Alias
    { "k" => "alias", "name" => type.name.to_s.delete_prefix("::") }
  when RBS::Types::Literal
    { "k" => "literal", "literal_type" => type.literal.class.name, "text" => type.literal.inspect,
      "symbol" => (type.literal.is_a?(Symbol) ? type.literal.to_s : nil) }
  when RBS::Types::Union
    { "k" => "union", "types" => type.types.map { |member| serialize_rbs_type(member) } }
  else
    # void, untyped, tuples, records, ...: the importer rejects these and quotes the RBS text.
    { "k" => "other", "text" => type.to_s }
  end
end

def serialize_rbs_function(function)
  unless function.is_a?(RBS::Types::Function)
    return { "unsupported" => "untyped or other non-function signature: #{function}" }
  end

  {
    "required" => function.required_positionals.map { |param| serialize_rbs_type(param.type) },
    "optional" => function.optional_positionals.map { |param| serialize_rbs_type(param.type) },
    "required_keywords" => function.required_keywords.map { |name, param| { "name" => name.to_s, "type" => serialize_rbs_type(param.type) } },
    "optional_keywords" => function.optional_keywords.map { |name, param| { "name" => name.to_s, "type" => serialize_rbs_type(param.type) } },
    "has_rest_positional" => !function.rest_positionals.nil?,
    "has_trailing_positionals" => !function.trailing_positionals.empty?,
    "has_rest_keywords" => !function.rest_keywords.nil?,
    "return" => serialize_rbs_type(function.return_type)
  }
end

def serialize_rbs_method(member)
  {
    "name" => member.name.to_s,
    "kind" => member.kind.to_s,
    "overloads" => member.overloads.map do |overload|
      method_type = overload.method_type
      serialize_rbs_function(method_type.type).merge("has_block" => !method_type.block.nil?)
    end
  }
end

# Modules, classes and type aliases (`type role = :admin | :operator`), flattened to one list.
# `attr_reader x: T` is reported as an attribute: for the importer it is a zero-argument method.
def collect_rbs_declarations(declarations, namespace, collected)
  declarations.each do |declaration|
    case declaration
    when RBS::AST::Declarations::TypeAlias
      collected << { "kind" => "alias", "name" => declaration.name.to_s.delete_prefix("::"), "type" => serialize_rbs_type(declaration.type) }
    when RBS::AST::Declarations::Module, RBS::AST::Declarations::Class
      name = (namespace + [declaration.name.to_s.delete_prefix("::")]).join("::")
      members = declaration.members
      collected << {
        "kind" => declaration.is_a?(RBS::AST::Declarations::Module) ? "module" : "class",
        "name" => name,
        "methods" => members.grep(RBS::AST::Members::MethodDefinition).map { |member| serialize_rbs_method(member) },
        "attrs" => members.select { |member| member.is_a?(RBS::AST::Members::AttrReader) || member.is_a?(RBS::AST::Members::AttrAccessor) }
                          .map { |member| { "name" => member.name.to_s, "type" => serialize_rbs_type(member.type) } }
      }
      collect_rbs_declarations(members.grep(RBS::AST::Declarations::Module) + members.grep(RBS::AST::Declarations::Class), [name], collected)
    end
  end
  collected
end

source_path = nil
rbs_path = nil
OptionParser.new do |parser|
  parser.on("--source PATH") { |path| source_path = path }
  parser.on("--rbs PATH") { |path| rbs_path = path }
end.parse!
abort "usage: parse_ruby.rb --source FILE.rb --rbs FILE.rbs" if source_path.nil? || rbs_path.nil?

parse_result = Prism.parse_file(source_path)
unless parse_result.errors.empty?
  parse_result.errors.each do |error|
    warn "#{source_path}:#{error.location.start_line}:#{error.location.start_column + 1}: syntax error: #{error.message}"
  end
  exit 2
end

begin
  _buffer, _directives, declarations = RBS::Parser.parse_signature(File.read(rbs_path))
rescue RBS::ParsingError => error
  warn "#{rbs_path}: RBS syntax error: #{error.message}"
  exit 2
end

puts JSON.generate(
  "source_path" => source_path,
  "ast" => serialize_node(parse_result.value),
  "declarations" => collect_rbs_declarations(declarations, [], [])
)
