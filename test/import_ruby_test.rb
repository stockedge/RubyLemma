#!/usr/bin/env ruby
# frozen_string_literal: true

# Tests for `lean_ruby import-ruby` (Ruby -> Lean).
#
# The differential part is what ties the importer to reality: the original Ruby methods are run by
# this Ruby on random and boundary inputs, the Lean that `import-ruby` generated from the same file
# is run by Lean on the same inputs, and the results must be identical. Everything else checks that
# the committed ImportedExamples/*.lean are what the importer produces now, and that Ruby outside
# the supported subset is rejected with a position instead of being approximated.

abort "Ruby >= 3.2 is required (found #{RUBY_VERSION})" unless Gem::Version.new(RUBY_VERSION) >= Gem::Version.new("3.2")

original_verbose = $VERBOSE
$VERBOSE = nil
Encoding.default_external = Encoding::UTF_8
$VERBOSE = original_verbose

require "json"
require "open3"
require "rbs"
require "tmpdir"

ROOT = File.expand_path("..", __dir__)
IMPORT_DIR = File.join(ROOT, "import_examples")
IMPORTED_LEAN_DIR = File.join(ROOT, "ImportedExamples")

SEED = Integer(ENV.fetch("SEED", "20261130"))
VECTORS_PER_METHOD = Integer(ENV.fetch("IMPORT_VECTORS", "120"))
puts "random seed: #{SEED} (rerun with SEED=#{SEED})"

@assertions = 0

def assert_eq(expected, actual, label)
  @assertions += 1
  raise "FAIL [#{label}]: expected #{expected.inspect}, got #{actual.inspect}" unless expected == actual
end

def assert_true(condition, label)
  @assertions += 1
  raise "FAIL [#{label}]" unless condition
end

def elan_env
  { "PATH" => [File.expand_path("~/.elan/bin"), ENV.fetch("PATH")].join(File::PATH_SEPARATOR) }
end

def camelize(snake)
  snake.split("_").map(&:capitalize).join
end

# Runs the importer, returning [status, generated Lean (stdout), stderr].
def import_ruby(source_path, rbs_path, *extra)
  stdout, stderr, status = Open3.capture3(
    elan_env, "lake", "exe", "lean_ruby", "import-ruby", "--source", source_path, "--rbs", rbs_path, *extra,
    chdir: ROOT
  )
  [status, stdout, stderr]
end

def compile_lean!(path)
  stdout, stderr, status = Open3.capture3(elan_env, "lake", "env", "lean", path, chdir: ROOT)
  raise "generated Lean does not compile (#{path}):\n#{stdout}#{stderr}" unless status.success?
end

# ---- the RBS file as a model of the values to generate ------------------------------------------------

# ActiveSupport's `present?`/`blank?`, which the policies call on records and nil. Plain Ruby has
# neither, and the original Ruby must run here exactly as it does in Rails.
class Object
  def blank? = respond_to?(:empty?) ? !!empty? : false
  def present? = !blank?
  def presence = present? ? self : nil
end

class String
  def blank? = match?(/\A[[:space:]]*\z/)
end

class NilClass
  def blank? = true
end

class Array
  def compact_blank = reject(&:blank?)
end

class FalseClass
  def blank? = true
end

module Enumerable
  def exclude?(object) = !include?(object)
end

class Range
  def exclude?(object) = !include?(object)
end

# A generated record: the class it stands for and the values of its fields.
Record = Struct.new(:class_name, :fields)

class RbsModel
  INTEGER_POOL = [0, 1, -1, 2, -2, 3, -3, 7, -7, 10, 11, -10, 50, 59, 60, 61, -59, -60, -61, 99, 100, 101, 120, -120, 15, 16, 45, 46, 49, 1440, 1441,
                  10**9, -(10**9), 10**18, -(10**18) + 1, 10**30, -(10**30)].freeze
  STRING_POOL = ["", "a", "abc", "日本語", "é", "😀x", "line\nbreak", "quote\"back\\slash", "tab\there", "same", "other",
                 "electric", "diesel"].freeze

  def initialize(rbs_path)
    _buffer, _directives, declarations = RBS::Parser.parse_signature(File.read(rbs_path))
    @aliases = {}
    @containers = {}
    declarations.each do |declaration|
      name = declaration.name.to_s.delete_prefix("::")
      case declaration
      when RBS::AST::Declarations::TypeAlias then @aliases[name] = declaration.type
      when RBS::AST::Declarations::Class, RBS::AST::Declarations::Module then @containers[name] = declaration
      end
    end
  end

  def container(name) = @containers.fetch(name)

  # The symbols of `type role = :admin | :operator`, or nil for any other alias.
  def enum_symbols(alias_name)
    type = @aliases.fetch(alias_name)
    members = type.is_a?(RBS::Types::Union) ? type.types : [type]
    members.all? { |m| m.is_a?(RBS::Types::Literal) && m.literal.is_a?(Symbol) } ? members.map(&:literal) : nil
  end

  def method_signature(container_name, method_name, singleton:)
    member = container(container_name).members.grep(RBS::AST::Members::MethodDefinition)
                                      .find { |m| m.name.to_s == method_name && (m.kind == :singleton) == singleton }
    function = member.overloads.first.method_type.type
    [function.required_positionals.map(&:type), function.return_type]
  end

  # Fields of a record class: attributes and zero-argument methods with a supported type, except the
  # imported methods, which are functions.
  def record_fields(class_name, imported)
    members = container(class_name).members
    attrs = members.grep(RBS::AST::Members::AttrReader).map { |m| [m.name.to_s, m.type] }
    zero_arg = members.grep(RBS::AST::Members::MethodDefinition).select do |m|
      m.kind == :instance && m.overloads.first.method_type.type.required_positionals.empty? && !imported.include?(m.name.to_s)
    end.map { |m| [m.name.to_s, m.overloads.first.method_type.type.return_type] }
    (attrs + zero_arg).select { |_, type| supported?(type) }.uniq(&:first)
  end

  def array_type?(type) = type.is_a?(RBS::Types::ClassInstance) && type.name.to_s.delete_prefix("::") == "Array"

  def supported?(type)
    case type
    when RBS::Types::Bases::Bool then true
    when RBS::Types::Optional then supported?(type.type)
    when RBS::Types::Alias then (name = type.name.to_s.delete_prefix("::")) && @aliases.key?(name) && !enum_symbols(name).nil?
    when RBS::Types::ClassInstance
      name = type.name.to_s.delete_prefix("::")
      if name == "Array"
        type.args.size == 1 && !array_type?(type.args.first) && supported?(type.args.first)
      else
        %w[Integer String].include?(name) || (type.args.empty? && @containers[name].is_a?(RBS::AST::Declarations::Class))
      end
    else false
    end
  end

  def random_integer(rng) = rng.rand < 0.5 ? INTEGER_POOL.sample(random: rng) : rng.rand(-250..250)

  def random_value(type, rng, imported)
    case type
    when RBS::Types::Bases::Bool then rng.rand < 0.5
    when RBS::Types::Optional then rng.rand < 0.3 ? nil : random_value(type.type, rng, imported)
    when RBS::Types::Alias then enum_symbols(type.name.to_s.delete_prefix("::")).sample(random: rng)
    when RBS::Types::ClassInstance
      case (name = type.name.to_s.delete_prefix("::"))
      when "Integer" then random_integer(rng)
      when "String" then STRING_POOL.sample(random: rng)
      when "Array" then Array.new(rng.rand(0..3)) { random_value(type.args.first, rng, imported) }
      else Record.new(name, record_fields(name, imported.fetch(name, [])).to_h { |field, field_type| [field, random_value(field_type, rng, imported)] })
      end
    else raise "no generator for #{type}"
    end
  end

  def boundary_values(type)
    case type
    when RBS::Types::Bases::Bool then [true, false]
    when RBS::Types::ClassInstance
      case type.name.to_s.delete_prefix("::")
      when "Integer" then INTEGER_POOL
      when "String" then STRING_POOL
      end
    when RBS::Types::Alias then enum_symbols(type.name.to_s.delete_prefix("::"))
    end
  end

  # Enums and records live in `namespace <container>`; the container's own class stays at the top level.
  def lean_type_name(type, namespace_name, class_names)
    name = type.is_a?(RBS::Types::Alias) ? camelize(type.name.to_s.delete_prefix("::")) : type.name.to_s.delete_prefix("::")
    class_names.include?(name) ? name : "#{namespace_name}.#{name}"
  end

  # A Lean term for a generated value. Names are written `«name»` so no keyword can break them.
  def lean_term(type, value, namespace_name, class_names)
    case type
    when RBS::Types::Bases::Bool then value.to_s
    when RBS::Types::Optional then value.nil? ? "none" : "(some #{lean_term(type.type, value, namespace_name, class_names)})"
    when RBS::Types::Alias then "#{lean_type_name(type, namespace_name, class_names)}.«#{value}»"
    when RBS::Types::ClassInstance
      case type.name.to_s.delete_prefix("::")
      when "Integer" then "(#{value} : Int)"
      when "Array" then "[#{value.map { |element| lean_term(type.args.first, element, namespace_name, class_names) }.join(", ")}]"
      when "String"
        escaped = value.gsub("\\", "\\\\\\\\").gsub('"', '\\"').gsub("\n", "\\n").gsub("\r", "\\r").gsub("\t", "\\t")
        "\"#{escaped}\""
      else
        field_types = value.fields.keys.to_h { |field| [field, field_type_of(value.class_name, field)] }
        fields = value.fields.map { |field, field_value| "«#{field.delete_suffix("?")}» := #{lean_term(field_types[field], field_value, namespace_name, class_names)}" }
        qualified = class_names.include?(value.class_name) ? value.class_name : "#{namespace_name}.#{value.class_name}"
        "({ #{fields.join(", ")} } : #{qualified})"
      end
    end
  end

  def field_type_of(class_name, field)
    members = container(class_name).members
    attr = members.grep(RBS::AST::Members::AttrReader).find { |m| m.name.to_s == field }
    return attr.type if attr

    members.grep(RBS::AST::Members::MethodDefinition).find { |m| m.name.to_s == field }.overloads.first.method_type.type.return_type
  end
end

# The Ruby object for a generated value: records become plain objects whose methods return the
# fields; a record of an imported class is an instance of the loaded class (allocated, so no
# constructor runs) so its own methods work, and inheritance is Ruby's own.
def ruby_object(value, classes)
  case value
  when Record
    object = (classes[value.class_name] || Object).then { |klass| klass == Object ? Object.new : klass.allocate }
    value.fields.each { |field, field_value| object.define_singleton_method(field) { ruby_object(field_value, classes) } }
    object
  when Array then value.map { |element| ruby_object(element, classes) }
  else value
  end
end

def ruby_result_text(type, value)
  case type
  when RBS::Types::Bases::Bool then value.to_s
  when RBS::Types::ClassInstance
    type.name.to_s == "String" ? value.unpack1("H*") : value.to_s
  else raise "no result formatter for #{type}"
  end
end

LEAN_DRIVER_HELPERS = <<~LEAN
  def hexOfString (s : String) : String :=
    String.join (s.toUTF8.toList.map fun (b : UInt8) =>
      let h := Nat.toDigits 16 b.toNat
      String.ofList (if h.length < 2 then '0' :: h else h))
LEAN

# One `do` block with hundreds of statements exceeds Lean's elaboration recursion depth, so the
# printing statements are split into chunks that `main` calls in order.
def lean_driver_main(print_lines, chunk_size: 40)
  chunks = print_lines.each_slice(chunk_size).to_a
  parts = chunks.each_with_index.map { |lines, index| "def part#{index} : IO Unit := do\n#{lines.join("\n")}\n" }
  calls = chunks.each_index.map { |index| "  part#{index}" }.join("\n")
  "#{parts.join("\n")}\ndef main : IO Unit := do\n#{calls}\n"
end

def lean_result_expression(type, call)
  type.is_a?(RBS::Types::ClassInstance) && type.name.to_s == "String" ? "hexOfString (#{call})" : "toString (#{call})"
end

def lean_name(ruby_name)
  ruby_name.delete_suffix("?")
end

# `import_examples/<name>.methods` lists the methods of a class to import, one per line.
def example_methods(name)
  path = File.join(IMPORT_DIR, "#{name}.methods")
  File.exist?(path) ? File.read(path).split.map(&:strip).reject(&:empty?) : nil
end

def example_import_args(name)
  methods = example_methods(name)
  methods ? ["--methods", methods.join(",")] : []
end

# ---- 1. committed Lean is current, and compiles ---------------------------------------------------

puts "[1/5] Checking that ImportedExamples/*.lean is what the importer generates, and that it compiles..."
examples = Dir.glob(File.join(IMPORT_DIR, "*.rb")).sort.map { |path| File.basename(path, ".rb") }
assert_true(!examples.empty?, "import_examples/*.rb exists")
examples.each do |name|
  status, stdout, stderr = import_ruby(File.join(IMPORT_DIR, "#{name}.rb"), File.join(IMPORT_DIR, "#{name}.rbs"), *example_import_args(name))
  raise "import-ruby failed for #{name}:\n#{stderr}" unless status.success?

  committed = File.join(IMPORTED_LEAN_DIR, "#{camelize(name)}.lean")
  assert_true(File.exist?(committed), "#{committed} is committed (run scripts/sync_imported.sh)")
  assert_true(File.read(committed) == stdout, "ImportedExamples/#{camelize(name)}.lean is current (run scripts/sync_imported.sh)")
  assert_true(!File.read(committed).include?("sorry"), "#{name}: generated Lean has no sorry")
end

# ---- 2. differential: real Ruby vs the generated Lean -----------------------------------------------

puts "[2/5] Running the original Ruby and the generated Lean on #{VECTORS_PER_METHOD} random + boundary vectors per method..."
rng = Random.new(SEED)
$total_vectors = 0

# `containers`: [[name, is_class, [imported method names] or nil for "every def self."]], in file order.
def differential_check(label, lean_source, model, containers, rng, namespace = nil)
  classes = containers.to_h { |name, _, _| [name, Object.const_get(name)] }
  class_names = containers.select { |_, is_class, _| is_class }.map(&:first)
  namespace_name = namespace || containers.first.first
  imported_by_class = containers.to_h { |name, _, methods| [name, methods || []] }
  expected_lines = []
  driver_lines = []
  containers.each do |container_name, is_class, selected|
    methods = selected || classes[container_name].singleton_methods(false).map(&:to_s).sort
    methods.each do |method_name|
      param_types, return_type = model.method_signature(container_name, method_name, singleton: !is_class)
      self_type = RBS::Types::ClassInstance.new(name: RBS::TypeName.parse(container_name), args: [], location: nil)
      argument_types = (is_class ? [self_type] : []) + param_types
      imported = imported_by_class
      vectors = []
      vectors.concat((model.boundary_values(argument_types[0]) || []).map { |v| [v] }) if argument_types.size == 1 && !is_class
      vectors.concat(Array.new(VECTORS_PER_METHOD) { argument_types.map { |t| model.random_value(t, rng, imported) } })
      vectors.uniq!
      vectors.each do |arguments|
        ruby_arguments = arguments.map { |value| ruby_object(value, classes) }
        result =
          if is_class
            ruby_arguments.first.public_send(method_name, *ruby_arguments.drop(1))
          else
            classes[container_name].public_send(method_name, *ruby_arguments)
          end
        expected_lines << ["#{container_name}##{method_name} #{arguments.inspect}", ruby_result_text(return_type, result)]
        terms = argument_types.zip(arguments).map { |t, value| model.lean_term(t, value, namespace_name, class_names) }
        call = (["#{container_name}.#{lean_name(method_name)}"] + terms).join(" ")
        driver_lines << "  IO.println (#{lean_result_expression(return_type, call)})"
      end
    end
  end

  Dir.mktmpdir do |dir|
    driver_path = File.join(dir, "driver.lean")
    File.write(driver_path, "#{lean_source}\n#{LEAN_DRIVER_HELPERS}\n#{lean_driver_main(driver_lines)}")
    stdout, stderr, status = Open3.capture3(elan_env, "lake", "env", "lean", "--run", driver_path, chdir: ROOT)
    raise "Lean driver failed for #{label}:\n#{stdout.lines.first(15).join}#{stderr}" unless status.success?

    lean_lines = stdout.lines.map(&:chomp)
    assert_eq(expected_lines.size, lean_lines.size, "#{label}: Lean printed one line per vector")
    expected_lines.zip(lean_lines).each do |(vector, ruby_result), lean_result|
      assert_eq(ruby_result, lean_result, "#{label}: Ruby and the generated Lean agree on #{vector}")
    end
    $total_vectors += expected_lines.size
  end
end

examples.each do |name|
  source_path = File.join(IMPORT_DIR, "#{name}.rb")
  rbs_path = File.join(IMPORT_DIR, "#{name}.rbs")
  _status, lean_source, _stderr = import_ruby(source_path, rbs_path, *example_import_args(name))
  load source_path
  selected = example_methods(name)
  differential_check(name, lean_source, RbsModel.new(rbs_path), [[camelize(name), !selected.nil?, selected]], rng)
end

# A program is a directory of Ruby files that call each other (a policy calling a Member, a class
# inheriting from another): `import_examples/<dir>/*.rb`, `<dir>.rbs` and `methods.txt` with
# `Class:method` lines.
Dir.glob(File.join(IMPORT_DIR, "*/")).sort.each do |dir|
  name = File.basename(dir)
  sources = Dir.glob(File.join(dir, "*.rb")).sort
  by_class = File.read(File.join(dir, "methods.txt")).split.map { |line| line.split(":", 2) }.group_by(&:first).transform_values { |pairs| pairs.map(&:last) }
  order = File.read(File.join(dir, "order.txt")).split
  namespace_file = File.join(dir, "namespace.txt")
  namespace = File.exist?(namespace_file) ? File.read(namespace_file).strip : nil
  args = sources.flat_map { |source| ["--source", source] } + by_class.flat_map { |klass, methods| ["--methods", "#{klass}:#{methods.join(",")}"] } +
         (namespace ? ["--namespace", namespace] : [])
  stdout, stderr, status = Open3.capture3(elan_env, "lake", "exe", "lean_ruby", "import-ruby", "--rbs", File.join(dir, "#{name}.rbs"), *args, chdir: ROOT)
  raise "import-ruby failed for program #{name}:\n#{stderr}" unless status.success?

  committed = File.join(IMPORTED_LEAN_DIR, "#{camelize(name)}.lean")
  assert_true(File.exist?(committed) && File.read(committed) == stdout, "ImportedExamples/#{camelize(name)}.lean is current (run scripts/sync_imported.sh)")
  order.each { |klass| load File.join(dir, "#{klass.gsub(/([a-z0-9])([A-Z])/, '\\1_\\2').downcase}.rb") }
  model = RbsModel.new(File.join(dir, "#{name}.rbs"))
  containers = order.map { |klass| [klass, true, by_class[klass]] }
  differential_check(name, stdout, model, containers, rng, namespace)
end
total_vectors = $total_vectors

# ---- 3. unsupported Ruby is rejected with a position --------------------------------------------------

puts "[3/5] Checking that unsupported Ruby is rejected, not approximated..."
REJECTIONS = [
  ["a while loop", "def self.f(n)\n    while n > 0\n      n -= 1\n    end\n    n\n  end", "(Integer) -> Integer", "loops"],
  ["a Float literal", "def self.f(n)\n    n + 1.5\n  end", "(Integer) -> Integer", "Float"],
  ["division by a variable", "def self.f(a, b)\n    a / b\n  end", "(Integer, Integer) -> Integer", "positive integer literal"],
  ["division by a negative literal", "def self.f(a)\n    a / -2\n  end", "(Integer) -> Integer", "positive literal"],
  ["division by zero", "def self.f(a)\n    a / 0\n  end", "(Integer) -> Integer", "positive literal"],
  ["modulo by a variable", "def self.f(a, b)\n    a % b\n  end", "(Integer, Integer) -> Integer", "positive integer literal"],
  ["modulo by a negative literal", "def self.f(a)\n    a % -2\n  end", "(Integer) -> Integer", "positive literal"],
  ["modulo by zero", "def self.f(a)\n    a % 0\n  end", "(Integer) -> Integer", "positive literal"],
  ["an unknown method", "def self.f(a)\n    puts a\n  end", "(Integer) -> Integer", "unknown method `puts`"],
  *%w[send public_send __send__].map do |dispatch|
    ["reflective Integer dispatch via #{dispatch}", "def self.f(a)\n    a.#{dispatch}(:abs)\n  end",
     "(Integer) -> Integer", "unsupported method `#{dispatch}` on Integer"]
  end,
  ["an instance variable", "def self.f(a)\n    @count + a\n  end", "(Integer) -> Integer", "instance_variable_read_node"],
  ["recursion", "def self.f(n)\n    n <= 0 ? 0 : f(n - 1)\n  end", "(Integer) -> Integer", "recursive methods"],
  ["mutual recursion", "def self.f(n)\n    g(n)\n  end\n\n  def self.g(n)\n    f(n)\n  end", "(Integer) -> Integer", "recursive methods"],
  ["Integer + String", "def self.f(a, s)\n    a + s\n  end", "(Integer, String) -> Integer", "must be Integer, found String"],
  ["String < String", "def self.f(a, b)\n    a < b\n  end", "(String, String) -> bool", "not supported on String"],
  ["a return type that differs from the RBS", "def self.f(a)\n    a > 1\n  end", "(Integer) -> Integer", "returns bool but the RBS says Integer"],
  ["a condition that is not bool", "def self.f(a)\n    a ? 1 : 2\n  end", "(Integer) -> Integer", "condition must be bool"],
  ["if without else as a value", "def self.f(a)\n    x = if a > 1 then 5 end\n    x\n  end", "(Integer) -> Integer", "without `else`"],
  ["a guard clause that does not return", "def self.f(a)\n    a + 1 if a > 1\n    a\n  end", "(Integer) -> Integer", "guard clause"],
  ["a conditional assignment followed by more code",
   "def self.f(a)\n    x = 1\n    if a > 1\n      x = 2\n    else\n      x = 3\n    end\n    x\n  end", "(Integer) -> Integer", "inside an `if` is not supported"],
  ["assignment to an outer variable inside a branch",
   "def self.f(a)\n    x = 1\n    if a > 1\n      x = 2\n      x\n    else\n      x\n    end\n  end", "(Integer) -> Integer", "outside this branch"],
  ["string interpolation with instance variable", 'def self.f(a)' + "\n" + '    "n=#@a"' + "\n" + '  end', "(Integer) -> String", "embedded_variable_node"],
  ["safe navigation", "def self.f(a)\n    a&.abs\n  end", "(Integer) -> Integer", "needs a nullable receiver"],
  ["a block method that is not supported", "def self.f(a)\n    [a, 1].partition { |x| x }\n  end", "(Integer) -> Integer", "unsupported block method `partition`"],
  ["a block on a non-array", "def self.f(a)\n    a.any? { |x| x }\n  end", "(Integer) -> bool", "needs an Array"],
  ["an instance method", "def f(a)\n    a\n  end", "(Integer) -> Integer", "only `def self.name`"],
  ["a default argument", "def self.f(a = 1)\n    a\n  end", "(Integer) -> Integer", "optionals"],
  ["a keyword argument", "def self.f(a:)\n    a\n  end", "(Integer) -> Integer", "keywords"],
  ["a parameter without an RBS type", "def self.f(a, b)\n    a\n  end", "(Integer) -> Integer", "2 parameter(s) in Ruby but 1 in the RBS"],
  ["a method missing from the RBS", "def self.f(a)\n    a\n  end\n\n  def self.g(a)\n    a\n  end", "(Integer) -> Integer", "`g` has no signature", :declare_first_only],
  ["a Float in the RBS", "def self.f(a)\n    a\n  end", "(Float) -> Integer", "unsupported RBS type `Float`"],
  ["an Array in the RBS", "def self.f(a)\n    a\n  end", "(Array[Integer]) -> Integer", "returns Array[Integer] but the RBS says Integer"],
  ["a generic type other than Array in the RBS", "def self.f(a)\n    a\n  end", "(Hash[String, Integer]) -> Integer", "only `Array[T]` is generic"],
  ["a nested array in the RBS", "def self.f(a)\n    a\n  end", "(Array[Array[Integer]]) -> Integer", "nested arrays"],
  ["a nullable value returned as non-nullable", "def self.f(a)\n    a\n  end", "(Integer?) -> Integer", "returns Integer? but the RBS says Integer"],
  ["a class that is not a symbol union or class", "def self.f(a)\n    a\n  end", "(Time) -> Integer", "unsupported RBS type `Time`"],
  ["unreachable code after return", "def self.f(a)\n    return 1\n    2\n  end", "(Integer) -> Integer", "unreachable"],
  ["a statement with no effect", "def self.f(a)\n    a + 1\n    a\n  end", "(Integer) -> Integer", "no effect"],
  ["a name that shadows what the printer writes", "def self.f(decide)\n    decide\n  end", "(Integer) -> Integer", "would shadow `decide`"],
  ["a bang method", "def self.f!(a)\n    a\n  end", "(Integer) -> Integer", "cannot be written as a Lean identifier"],
  ["a call on another constant", "def self.f(a)\n    Math.abs(a)\n  end", "(Integer) -> Integer", "calls on `Math`"],
  ["a symbol that no enum has", "def self.f(r)\n    r == :nobody\n  end", "(role) -> bool", "not a member of any symbol-union type", nil,
   "type role = :admin | :operator\n"],
  ["a symbol shared by two enums without a typed side", "def self.f(x, y)\n    :admin == :admin\n  end", "(a, b) -> bool", "belongs to several", nil,
   "type a = :admin | :x\ntype b = :admin | :y\n"],
  ["nil with no known type", "def self.f(a)\n    x = nil\n    a\n  end", "(Integer) -> Integer", "`nil` needs a known nullable type"],
  ["nil? on a value that is never nil", "def self.f(a)\n    a.nil?\n  end", "(Integer) -> bool", "never nil"],
  ["== nil on a value that is never nil", "def self.f(a)\n    a == nil\n  end", "(Integer) -> bool", "never nil"],
  ["&& with a nullable left operand", "def self.f(a)\n    a && true\n  end", "(bool?) -> bool", "operand of `&&`"],
  ["present? on a nullable bool", "def self.f(a)\n    a.present?\n  end", "(bool?) -> bool", "false for `false`"],
  ["an Integer used as a condition", "def self.f(a)\n    a ? 1 : 0\n  end", "(Integer) -> Integer", "condition must be bool or nullable"],
  ["case without else that is not exhaustive", "def self.f(r)\n    case r\n    when :admin then 1\n    end\n  end", "(role) -> Integer", "without `else`", nil,
   "type role = :admin | :operator\n"],
  ["a field the RBS does not declare", "def self.f(m)\n    m.missing\n  end", "(M) -> bool", "not a usable field of `M`", nil,
   "class M\n  attr_reader known: bool\nend\n"],
  ["a field of an unsupported type", "def self.f(m)\n    m.items\n  end", "(M) -> bool", "not a usable field of `M`", nil,
   "class M\n  attr_reader items: Hash[String, Integer]\nend\n"],
  ["records compared with ==", "def self.f(a, b)\n    a == b\n  end", "(M, M) -> bool", "compared by identity", nil,
   "class M\n  attr_reader known: bool\nend\n"],
  ["classes that reference each other", "def self.f(a)\n    true\n  end", "(A) -> bool", "cycle", nil,
   "class A\n  attr_reader b: B\nend\nclass B\n  attr_reader a: A\nend\n"],
  ["a field read with an argument", "def self.f(m)\n    m.known(1)\n  end", "(M) -> bool", "takes no arguments", nil,
   "class M\n  attr_reader known: bool\nend\n"],
  ["a method of an enum", "def self.f(r)\n    r.to_s == \"a\"\n  end", "(role) -> bool", "not defined on", nil,
   "type role = :admin | :operator\n"],
].freeze

Dir.mktmpdir do |dir|
  REJECTIONS.each_with_index do |(label, body, signature, expected_message, declare_first_only, preamble), index|
    source = File.join(dir, "case#{index}.rb")
    rbs = File.join(dir, "case#{index}.rbs")
    File.write(source, "module Probe\n  #{body}\nend\n")
    declared = body.scan(/def (?:self\.)?(\w+!?)/).flatten.uniq
    declared = declared.first(1) if declare_first_only
    File.write(rbs, "#{preamble}module Probe\n#{declared.map { |method| "  def self.#{method}: #{signature}\n" }.join}end\n")
    status, stdout, stderr = import_ruby(source, rbs)
    assert_true(!status.success?, "#{label}: rejected")
    assert_eq("", stdout, "#{label}: no Lean is written")
    assert_true(stderr.include?(expected_message), "#{label}: error mentions #{expected_message.inspect}, got #{stderr.strip.inspect}")
    assert_true(stderr.match?(/case#{index}\.(rb|rbs):(\d+:\d+: |)/) || stderr.include?("RBS"), "#{label}: error names the file")
  end

  class_source = File.join(dir, "klass.rb")
  class_rbs = File.join(dir, "klass.rbs")
  File.write(class_source, "class Probe\n  def ok?\n    flag?\n  end\n\n  def other?\n    while true\n    end\n  end\nend\n")
  File.write(class_rbs, "class Probe\n  def flag?: () -> bool\n  def ok?: () -> bool\n  def other?: () -> bool\nend\n")
  status, _stdout, stderr = import_ruby(class_source, class_rbs)
  assert_true(!status.success? && stderr.include?("needs --methods"), "a class without --methods is rejected")
  status, stdout, stderr = import_ruby(class_source, class_rbs, "--methods", "ok?")
  assert_true(status.success?, "an unsupported method that is not selected does not matter: #{stderr}")
  assert_true(stdout.include?("def ok (self : Probe) : Bool"), "the selected method of a class is imported")
  status, _stdout, stderr = import_ruby(class_source, class_rbs, "--methods", "other?")
  assert_true(!status.success? && stderr.include?("loops"), "an unsupported selected method is rejected")
  status, _stdout, stderr = import_ruby(class_source, class_rbs, "--methods", "absent")
  assert_true(!status.success? && stderr.include?("does not define"), "--methods naming a missing method is rejected")

  syntax_source = File.join(dir, "syntax.rb")
  File.write(syntax_source, "module Probe\n  def self.f(a\n    a\n  end\nend\n")
  File.write(File.join(dir, "syntax.rbs"), "module Probe\n  def self.f: (Integer) -> Integer\nend\n")
  status, _stdout, stderr = import_ruby(syntax_source, File.join(dir, "syntax.rbs"))
  assert_true(!status.success? && stderr.include?("syntax error"), "a Ruby syntax error is reported")

  two_modules = File.join(dir, "two.rb")
  File.write(two_modules, "module A\nend\nmodule B\nend\n")
  File.write(File.join(dir, "two.rbs"), "module A\nend\n")
  status, _stdout, stderr = import_ruby(two_modules, File.join(dir, "two.rbs"))
  assert_true(!status.success? && stderr.include?("exactly one `module"), "two modules are rejected")

  missing = import_ruby(File.join(dir, "absent.rb"), File.join(dir, "two.rbs"))
  assert_true(!missing[0].success?, "a missing source file is an error")

  status, _stdout, stderr = import_ruby(two_modules, File.join(dir, "two.rbs"), "--ruby", "definitely-not-a-ruby")
  assert_true(!status.success? && stderr.include?("cannot run `definitely-not-a-ruby`"), "a missing Ruby executable is explained")
end

# ---- 4. awkward but legal names ----------------------------------------------------------------------

puts "[4/5] Checking Lean keywords and '?' names, and the generated Lean against Ruby..."
Dir.mktmpdir do |dir|
  source = File.join(dir, "keywords.rb")
  rbs = File.join(dir, "keywords.rbs")
  File.write(source, <<~RUBY)
    module Keywords
      def self.at(from, by)
        match = from + by
        section = match * 2
        section
      end

      def self.open?(prefix)
        prefix > 0
      end
    end
  RUBY
  File.write(rbs, "module Keywords\n  def self.at: (Integer, Integer) -> Integer\n  def self.open?: (Integer) -> bool\nend\n")
  status, stdout, stderr = import_ruby(source, rbs)
  raise "import of Lean-keyword names failed:\n#{stderr}" unless status.success?

  lean_path = File.join(dir, "Keywords.lean")
  File.write(lean_path, stdout)
  compile_lean!(lean_path)
  assert_true(stdout.include?("«at»") && stdout.include?("«match»") && stdout.include?("«prefix»"), "Lean keywords are quoted")

  load source
  driver_path = File.join(dir, "driver.lean")
  File.write(driver_path, "#{stdout}\ndef main : IO Unit := do\n  IO.println (toString (Keywords.«at» 3 (-9)))\n  IO.println (toString (Keywords.«open» (-1)))\n")
  lean_out, lean_err, lean_status = Open3.capture3(elan_env, "lake", "env", "lean", "--run", driver_path, chdir: ROOT)
  raise "keyword driver failed:\n#{lean_err}" unless lean_status.success?

  assert_eq([Keywords.at(3, -9).to_s, Keywords.open?(-1).to_s], lean_out.lines.map(&:chomp), "keyword-named methods agree with Ruby")
end

# ---- 5. relation-style Array methods, nested class names, overrides that are not imported ----------------

puts "[5/5] Checking exists?/where on Arrays, A::B classes and overrides that are not imported..."
Dir.mktmpdir do |dir|
  source = File.join(dir, "relations.rb")
  rbs = File.join(dir, "relations.rbs")
  File.write(source, <<~RUBY)
    class Relations
      def any_rows?
        rows.exists?
      end

      def has_row_with_id?
        return false if rows.empty?

        rows.exists?(id: wanted_id)
      end

      def kept_rows_count
        rows.where(id: wanted_id, owner: wanted_owner).size
      end

      def first_match_present?
        rows.find_by(id: wanted_id).present?
      end
    end
  RUBY
  File.write(rbs, <<~RBS)
    class Row
      attr_reader id: Integer
      attr_reader owner: Integer
    end
    class Relations
      attr_reader rows: Array[Row]
      attr_reader wanted_id: Integer
      attr_reader wanted_owner: Integer
      def any_rows?: () -> bool
      def has_row_with_id?: () -> bool
      def kept_rows_count: () -> Integer
      def first_match_present?: () -> bool
    end
  RBS
  status, stdout, stderr = import_ruby(source, rbs, "--methods", "any_rows?,has_row_with_id?,kept_rows_count,first_match_present?")
  raise "relation import failed:\n#{stderr}" unless status.success?

  lean_path = File.join(dir, "Relations.lean")
  File.write(lean_path, stdout)
  compile_lean!(lean_path)

  row_struct = Struct.new(:id, :owner)
  cases = [
    [[], 1, 1], [[[1, 1]], 1, 1], [[[1, 2], [2, 1]], 1, 1], [[[1, 1], [1, 1], [2, 2]], 1, 1], [[[3, 3]], 1, 2],
  ]
  expected = cases.flat_map do |rows, wanted_id, wanted_owner|
    objects = rows.map { |id, owner| row_struct.new(id, owner) }
    [!objects.empty?,
     !objects.empty? && objects.any? { |row| row.id == wanted_id },
     objects.count { |row| row.id == wanted_id && row.owner == wanted_owner },
     !objects.find { |row| row.id == wanted_id }.nil?].map(&:to_s)
  end
  calls = cases.flat_map do |rows, wanted_id, wanted_owner|
    list = "[" + rows.map { |id, owner| "{ id := #{id}, owner := #{owner} }" }.join(", ") + "]"
    value = "({ rows := #{list}, wanted_id := #{wanted_id}, wanted_owner := #{wanted_owner} } : Relations)"
    ["Relations.any_rows #{value}", "Relations.has_row_with_id #{value}", "Relations.kept_rows_count #{value}", "Relations.first_match_present #{value}"]
  end
  driver_path = File.join(dir, "relations_driver.lean")
  File.write(driver_path, "#{stdout}\ndef main : IO Unit := do\n#{calls.map { |call| "  IO.println (toString (#{call}))\n" }.join}")
  lean_out, lean_err, lean_status = Open3.capture3(elan_env, "lake", "env", "lean", "--run", driver_path, chdir: ROOT)
  raise "relation driver failed:\n#{lean_err}#{lean_out}" unless lean_status.success?

  assert_eq(expected, lean_out.lines.map(&:chomp), "exists?/where/find_by on an Array agree with Ruby")

  File.write(File.join(dir, "bad_hash.rb"), "module Probe\n  def self.f(a)\n    a == { id: 1 }\n  end\nend\n")
  File.write(File.join(dir, "bad_hash.rbs"), "module Probe\n  def self.f: (Integer) -> bool\nend\n")
  status, _stdout, stderr = import_ruby(File.join(dir, "bad_hash.rb"), File.join(dir, "bad_hash.rbs"))
  assert_true(!status.success? && stderr.include?("only supported as the argument of `where`"), "a hash outside where/exists?/find_by is rejected")

  # `class A::B` is the Lean namespace `A.B`.
  File.write(File.join(dir, "nested.rb"), "class Outer::Inner < Base\n  def allowed?\n    flag?\n  end\nend\n")
  File.write(File.join(dir, "nested.rbs"), "class Base\nend\nclass Outer::Inner < Base\n  def flag?: () -> bool\n  def allowed?: () -> bool\nend\n")
  status, stdout, stderr = import_ruby(File.join(dir, "nested.rb"), File.join(dir, "nested.rbs"), "--methods", "allowed?")
  assert_true(status.success?, "class Outer::Inner is imported: #{stderr}")
  assert_true(stdout.include?("def allowed (self : Outer.Inner) : Bool"), "class Outer::Inner becomes Lean Outer.Inner")
  File.write(File.join(dir, "Nested.lean"), stdout)
  compile_lean!(File.join(dir, "Nested.lean"))
  status, stdout, stderr = import_ruby(File.join(dir, "nested.rb"), File.join(dir, "nested.rbs"), "--methods", "Outer::Inner:allowed?")
  assert_true(status.success? && stdout.include?("def allowed (self : Outer.Inner)"), "--methods Outer::Inner:allowed? names a nested class: #{stderr}")

  # `Klass.new(a, b)` follows the Ruby initialize assignments, including reordered fields.
  File.write(File.join(dir, "ctor_outer.rb"), "class CtorOuter\n  def flag?\n    true\n  end\n  def ok?\n    CtorInner.new(3, flag?).allowed?\n  end\nend\n")
  File.write(File.join(dir, "ctor_inner.rb"), "class CtorInner\n  attr_reader :flag, :n\n  def initialize(n, flag)\n    @flag = flag\n    @n = n\n  end\n  def self.build(n, flag)\n    new(n, flag)\n  end\n  def allowed?\n    flag && n > 2\n  end\nend\n")
  File.write(File.join(dir, "ctor.rbs"), "class CtorInner\n  attr_reader flag: bool\n  attr_reader n: Integer\n  def self.build: (Integer, bool) -> CtorInner\n  def allowed?: () -> bool\nend\nclass CtorOuter\n  def flag?: () -> bool\n  def ok?: () -> bool\nend\n")
  status, stdout, stderr = import_ruby(File.join(dir, "ctor_outer.rb"), File.join(dir, "ctor.rbs"), "--source", File.join(dir, "ctor_inner.rb"),
                                       "--methods", "CtorOuter:ok?", "--methods", "CtorInner:allowed?,build")
  assert_true(status.success?, "Klass.new on an imported record is imported: #{stderr}")
  assert_true(stdout.include?("CtorInner.allowed (CtorInner.mk self.flag 3)"), "Klass.new follows initialize field assignments")
  ctor_lean = File.join(dir, "Ctor.lean")
  File.write(ctor_lean, <<~LEAN)
    #{stdout}
    theorem ctor_reordered_initialize_matches_fields :
        CtorOuter.ok (CtorOuter.mk true) = true := by decide
  LEAN
  compile_lean!(ctor_lean)
  assert_true(status.success?, "receiverless `new` inside a class method uses its own initializer")
  ctor_method_lean = File.join(dir, "CtorMethod.lean")
  File.write(ctor_method_lean, <<~LEAN)
    #{stdout}
    theorem build_preserves_initialize_order (n : Int) (flag : Bool) :
        CtorInner.build n flag = CtorInner.mk flag n := by rfl
  LEAN
  compile_lean!(ctor_method_lean)
  ruby_build_stdout, ruby_build_stderr, ruby_build_status = Open3.capture3(
    RbConfig.ruby, "-rjson", "-e", "load 'ctor_inner.rb'; built = CtorInner.build(7, true); puts JSON.generate([built.flag, built.n])", chdir: dir
  )
  raise "Ruby class-method constructor fixture failed: #{ruby_build_stderr}" unless ruby_build_status.success?
  assert_eq("[true,7]\n", ruby_build_stdout, "Ruby receiverless new preserves class initializer fields")
  ruby_ctor_stdout, ruby_ctor_stderr, ruby_ctor_status = Open3.capture3(
    RbConfig.ruby, "-e", "load 'ctor_inner.rb'; load 'ctor_outer.rb'; puts CtorOuter.new.ok?", chdir: dir
  )
  raise "Ruby constructor fixture failed: #{ruby_ctor_stderr}" unless ruby_ctor_status.success?
  assert_eq("true\n", ruby_ctor_stdout, "Ruby initialize and the Lean record use the same reordered field values")
  File.write(File.join(dir, "ctor_bad.rb"), "class CtorOuter\n  def ok?\n    CtorInner.new(flag?).allowed?\n  end\nend\n")
  status, _stdout, stderr = import_ruby(File.join(dir, "ctor_bad.rb"), File.join(dir, "ctor.rbs"), "--source", File.join(dir, "ctor_inner.rb"),
                                        "--methods", "CtorOuter:ok?", "--methods", "CtorInner:allowed?")
  assert_true(!status.success? && stderr.include?("Ruby `initialize` requires 2"), "Klass.new with the wrong number of arguments is rejected")

  File.write(File.join(dir, "ctor_transformed.rb"), "class CtorInner\n  def initialize(n, flag)\n    @flag = flag\n    @n = n + 1\n  end\n  def allowed?\n    flag && n > 2\n  end\nend\n")
  status, _stdout, stderr = import_ruby(File.join(dir, "ctor_outer.rb"), File.join(dir, "ctor.rbs"), "--source", File.join(dir, "ctor_transformed.rb"),
                                        "--methods", "CtorOuter:ok?", "--methods", "CtorInner:allowed?")
  assert_true(!status.success? && stderr.include?("not a direct one-to-one field assignment"), "a transformed Ruby initializer cannot be lowered as a record constructor")

  status, _stdout, stderr = import_ruby(File.join(dir, "ctor_outer.rb"), File.join(dir, "ctor.rbs"),
                                        "--methods", "CtorOuter:ok?", "--methods", "CtorInner:allowed?")
  assert_true(!status.success? && stderr.include?("`CtorInner.new`"), "a constructor without its Ruby class source is rejected rather than modelled")

  # Pure `Array#each` ignores every block value and returns the receiver; prove this for all inputs.
  File.write(File.join(dir, "each_probe.rb"), <<~'RUBY')
    class EachProbe
      attr_reader :rows

      def initialize(rows)
        @rows = rows
      end

      def identity
        rows.each { |row| row + 1 }
      end
    end
  RUBY
  File.write(File.join(dir, "each_probe.rbs"), <<~'RBS')
    class EachProbe
      attr_reader rows: Array[Integer]
      def identity: () -> Array[Integer]
    end
  RBS
  status, stdout, stderr = import_ruby(File.join(dir, "each_probe.rb"), File.join(dir, "each_probe.rbs"),
                                       "--methods", "EachProbe:identity")
  assert_true(status.success?, "a pure `each` block is imported: #{stderr}")
  each_lean = File.join(dir, "EachProbe.lean")
  File.write(each_lean, <<~LEAN)
    #{stdout}
    theorem each_returns_receiver_for_every_input (self : EachProbe) :
        EachProbe.identity self = self.rows := by rfl
  LEAN
  compile_lean!(each_lean)
  each_cases = [[], [1], [1, 2, 3], [-4, 0, -1], [2, 2, 2]]
  each_cases.each do |rows|
    rows_literal = "[" + rows.join(", ") + "]"
    ruby_out, ruby_err, ruby_status = Open3.capture3(
      RbConfig.ruby, "-e", "load 'each_probe.rb'; puts(EachProbe.new(#{rows_literal}).identity == #{rows_literal})", chdir: dir
    )
    raise "Ruby each fixture failed: #{ruby_err}" unless ruby_status.success?
    assert_eq("true\n", ruby_out, "Ruby Array#each returns the original receiver for #{rows.inspect}")
  end

  File.write(File.join(dir, "each_with_index_probe.rb"), <<~'RUBY')
    class EachWithIndexProbe
      attr_reader :rows

      def initialize(rows)
        @rows = rows
      end

      def identity
        rows.each_with_index { |row, index| row + index }
      end

      def numbered_identity
        rows.each_with_index { _1 + _2 }
      end
    end
  RUBY
  File.write(File.join(dir, "each_with_index_probe.rbs"), <<~'RBS')
    class EachWithIndexProbe
      attr_reader rows: Array[Integer]
      def identity: () -> Array[Integer]
      def numbered_identity: () -> Array[Integer]
    end
  RBS
  status, stdout, stderr = import_ruby(File.join(dir, "each_with_index_probe.rb"), File.join(dir, "each_with_index_probe.rbs"),
                                       "--methods", "EachWithIndexProbe:identity,numbered_identity")
  assert_true(status.success?, "a pure two-parameter `each_with_index` block is imported: #{stderr}")
  each_with_index_lean = File.join(dir, "EachWithIndexProbe.lean")
  File.write(each_with_index_lean, <<~LEAN)
    #{stdout}
    theorem each_with_index_returns_receiver_for_every_input (self : EachWithIndexProbe) :
        EachWithIndexProbe.identity self = self.rows := by rfl
    theorem numbered_each_with_index_returns_receiver_for_every_input (self : EachWithIndexProbe) :
        EachWithIndexProbe.numbered_identity self = self.rows := by rfl
  LEAN
  compile_lean!(each_with_index_lean)
  each_with_index_cases = [[], [1], [1, 2, 3], [-4, 0, -1], [2, 2, 2]]
  each_with_index_cases.each do |rows|
    rows_literal = "[" + rows.join(", ") + "]"
    ruby_out, ruby_err, ruby_status = Open3.capture3(
      RbConfig.ruby, "-e", "load 'each_with_index_probe.rb'; probe = EachWithIndexProbe.new(#{rows_literal}); puts(probe.identity == #{rows_literal} && probe.numbered_identity == #{rows_literal})", chdir: dir
    )
    raise "Ruby each_with_index fixture failed: #{ruby_err}" unless ruby_status.success?
    assert_eq("true\n", ruby_out, "Ruby Array#each_with_index returns the original receiver for #{rows.inspect}")
  end

  File.write(File.join(dir, "each_effect.rb"), <<~'RUBY')
    module EachEffect
      def self.run(rows)
        rows.each { |row| audit(row) }
      end
    end
  RUBY
  File.write(File.join(dir, "each_effect.rbs"), "module EachEffect\n  def self.run: (Array[Integer]) -> Array[Integer]\nend\n")
  status, _stdout, stderr = import_ruby(File.join(dir, "each_effect.rb"), File.join(dir, "each_effect.rbs"))
  assert_true(!status.success? && stderr.include?("unknown method `audit`"),
              "a side-effecting or otherwise unsupported callback is not silently erased by `each`")

  # A literal in statement position (what a deleted guard clause leaves behind) is dropped.
  File.write(File.join(dir, "literal.rb"), "module Probe\n  def self.f(a)\n    nil\n\n    a + 1\n  end\nend\n")
  File.write(File.join(dir, "literal.rbs"), "module Probe\n  def self.f: (Integer) -> Integer\nend\n")
  status, stdout, stderr = import_ruby(File.join(dir, "literal.rb"), File.join(dir, "literal.rbs"))
  assert_true(status.success? && stdout.include?("a + 1"), "a literal statement before the last one is ignored: #{stderr}")

  # `return v if x.nil?` narrows `x` afterwards; an oracle field and a predicate of one stem may coexist.
  File.write(File.join(dir, "narrow.rb"), "class Narrow\n  def next_count(count)\n    return 0 if count.nil?\n\n    count + 1\n  end\n\n  def rows_present?\n    rows.exists?\n  end\nend\n")
  File.write(File.join(dir, "narrow.rbs"), "class NRow\n  attr_reader id: Integer\nend\nclass Narrow\n  attr_reader rows: Array[NRow]\n  def next_count: (Integer?) -> Integer\n  def rows_present?: () -> bool\nend\n")
  status, stdout, stderr = import_ruby(File.join(dir, "narrow.rb"), File.join(dir, "narrow.rbs"), "--methods", "next_count,rows_present?")
  assert_true(status.success?, "a nil guard narrows the parameter: #{stderr}")
  File.write(File.join(dir, "Narrow.lean"), stdout)
  compile_lean!(File.join(dir, "Narrow.lean"))
  File.write(File.join(dir, "collide.rb"), "class Collide\n  def items_present?\n    items.exists?\n  end\nend\n")
  File.write(File.join(dir, "collide.rbs"), "class CItem\n  attr_reader id: Integer\nend\nclass Collide\n  attr_reader items: Array[CItem]\n  def items_present?: () -> bool\n  def items?: () -> bool\nend\n")
  File.write(File.join(dir, "collide2.rb"), "class Collide\n  def items?\n    items.exists?\n  end\nend\n")
  status, stdout, stderr = import_ruby(File.join(dir, "collide2.rb"), File.join(dir, "collide.rbs"), "--methods", "items?")
  assert_true(status.success? && stdout.include?("def «items?» (self : Collide)"), "a predicate next to a field of the same stem keeps its `?`: #{stderr}")
  File.write(File.join(dir, "Collide.lean"), stdout)
  compile_lean!(File.join(dir, "Collide.lean"))

  # Relation-style scopes: `scope` is an Array of rows. Each case isolates one construct in `resolve`.
  File.write(File.join(dir, "scopes.rbs"), <<~'RBS')
    class Team
      attr_reader id: Integer
    end
    class Folder
      attr_reader owner: Integer
    end
    class Document
      attr_reader id: Integer
    end
    class Account
      attr_reader id: Integer
    end
    class Handler
      attr_reader account: Account
    end
    class Watcher
      attr_reader account: Account
    end
    class Row
      attr_reader id: Integer
      attr_reader folder: Folder
      attr_reader document: Document
      attr_reader team: Team
      attr_reader handler: Handler?
      attr_reader watcher: Watcher?
    end
    class Member
      attr_reader id: Integer
      attr_reader account: Account
      attr_reader readable_documents: Array[Document]
      attr_reader owned_teams: Array[Team]
      attr_reader joined_teams: Array[Team]
      def active?: () -> bool
      def permits?: (Document) -> bool
      def allows?: (Document) -> bool
    end
    class AllPolicy
      attr_reader member: Member
      def index?: () -> bool
    end
    class AllPolicy::Scope
      attr_reader member: Member
      attr_reader scope: Array[Row]
      def resolve: () -> Array[Row]
    end
    class NonePolicy
      attr_reader member: Member
      def index?: () -> bool
    end
    class NonePolicy::Scope
      attr_reader member: Member
      attr_reader scope: Array[Row]
      def resolve: () -> Array[Row]
    end
    class JoinPolicy
      attr_reader member: Member
      def index?: () -> bool
    end
    class JoinPolicy::Scope
      attr_reader member: Member
      attr_reader scope: Array[Row]
      def resolve: () -> Array[Row]
    end
    class SubqueryPolicy
      attr_reader member: Member
      def index?: () -> bool
    end
    class SubqueryPolicy::Scope
      attr_reader member: Member
      attr_reader scope: Array[Row]
      def resolve: () -> Array[Row]
    end
    class OrPolicy
      attr_reader member: Member
      def index?: () -> bool
    end
    class OrPolicy::Scope
      attr_reader member: Member
      attr_reader scope: Array[Row]
      def resolve: () -> Array[Row]
    end
    class PresencePolicy
      attr_reader member: Member
      def index?: () -> bool
    end
    class PresencePolicy::Scope
      attr_reader member: Member
      attr_reader scope: Array[Row]
      def resolve: () -> Array[Row]
    end
    class EagerPolicy
      attr_reader member: Member
      def index?: () -> bool
    end
    class EagerPolicy::Scope
      attr_reader member: Member
      attr_reader scope: Array[Row]
      def resolve: () -> Array[Row]
    end
    class OraclePolicy
      attr_reader member: Member
      attr_reader record: Document
      def show?: () -> bool
      def download?: () -> bool
    end
  RBS
  scope_sources = <<~'RUBY'.split(/\n\n(?=class )/).each_with_index.map do |source, index|
    class AllPolicy < ApplicationPolicy
      class Scope < Scope
        def resolve
          scope.all
        end
      end
    end

    class NonePolicy < ApplicationPolicy
      class Scope < Scope
        def resolve
          scope.none
        end
      end
    end

    class JoinPolicy < ApplicationPolicy
      class Scope < Scope
        def resolve
          scope.joins(:folder).where(folder: { owner: member.account.id })
        end
      end
    end

    class SubqueryPolicy < ApplicationPolicy
      class Scope < Scope
        def resolve
          documents = member.readable_documents
          scope.where(document: documents)
        end
      end
    end

    class OrPolicy < ApplicationPolicy
      class Scope < Scope
        def resolve
          scope.where(id: member.id).or(scope.where(id: member.account.id))
        end
      end
    end

    class PresencePolicy < ApplicationPolicy
      class Scope < Scope
        def resolve
          scope.where(team: member.joined_teams.presence || Team.none)
        end
      end
    end

    class EagerPolicy < ApplicationPolicy
      class Scope < Scope
        def resolve
          scope.eager_load(:handler).where(handler: { account: member.account })
        end
      end
    end

    class OraclePolicy < ApplicationPolicy
      def show?
        member.permits?(record)
      end

      def download?
        member.allows?(record) && member.active?
      end
    end
  RUBY
    path = File.join(dir, "scope_case#{index}.rb")
    source = source.sub(/\nend\z/, "\n\n  def index?\n    member.active?\n  end\nend") unless source.start_with?("class OraclePolicy")
    File.write(path, "#{source}\n")
    path
  end
  scope_methods = %w[AllPolicy NonePolicy JoinPolicy SubqueryPolicy OrPolicy PresencePolicy EagerPolicy].flat_map { |name| ["--methods", "#{name}:index?", "--methods", "#{name}::Scope:resolve"] }
  status, stdout, stderr = import_ruby(scope_sources.first, File.join(dir, "scopes.rbs"),
                                       *scope_sources.drop(1).flat_map { |path| ["--source", path] },
                                       *scope_methods, "--methods", "OraclePolicy:show?,download?")
  assert_true(status.success?, "relation-style scopes and one-argument oracles are imported: #{stderr}")
  File.write(File.join(dir, "Scopes.lean"), stdout)
  compile_lean!(File.join(dir, "Scopes.lean"))
  assert_true(stdout.include?("__element.folder.owner"), "where(assoc: { field: x }) tests the field path")
  assert_true(stdout.include?("__element.id = __candidate.id"), "where(assoc: relation) compares records by id")
  assert_true(stdout.include?("permits_asked : List") && stdout.include?("permits_answers : List Bool"), "a one-argument oracle becomes two list fields")
  status, stdout, stderr = import_ruby(scope_sources.last, File.join(dir, "scopes.rbs"), "--methods", "show?")
  assert_true(status.success? && !stdout.include?("resolve"), "a bare --methods does not select the nested class: #{stderr}")

  # A child that overrides `create?` without importing it must not get the parent's `create?`, nor
  # the parent's `new?` (which calls `create?`): the copies would describe a different program.
  File.write(File.join(dir, "parent.rb"), "class Parent\n  def create?\n    false\n  end\n\n  def new?\n    create?\n  end\n\n  def show?\n    true\n  end\nend\n")
  File.write(File.join(dir, "child.rb"), "class Child < Parent\n  def create?\n    flag?\n  end\n\n  def other?\n    true\n  end\nend\n")
  File.write(File.join(dir, "inherit.rbs"), "class Parent\n  def create?: () -> bool\n  def new?: () -> bool\n  def show?: () -> bool\nend\nclass Child < Parent\n  def other?: () -> bool\nend\n")
  status, stdout, stderr = import_ruby(File.join(dir, "parent.rb"), File.join(dir, "inherit.rbs"), "--source", File.join(dir, "child.rb"),
                                       "--methods", "Parent:create?,new?,show?", "--methods", "Child:other?")
  assert_true(status.success?, "overriding an unimported method is imported: #{stderr}")
  assert_true(stdout.include?("def «show» (_self : Child)") && !stdout.match?(/def (create|«new»|new) \((_)?self : Child\)/),
              "the child inherits show? only: create? is overridden and new? depends on it")
end

# ---- 6. extended syntax & semantics (keywords, optionals, class << self, constants, &:sym, ranges, strings, arrays, flow narrowing) ----

puts "[6/6] Checking extended Ruby syntax & semantics differentially against Ruby..."
Dir.mktmpdir do |dir|
  ext_rbs = File.join(dir, "ext_features.rbs")
  File.write(ext_rbs, <<~'RBS')
    class ExtItem
      attr_reader id: Integer
      attr_reader flag: bool
      attr_reader score: Integer
      attr_reader score_opt: Integer?
      def active?: () -> bool
      def maybe_score: () -> Integer?
    end
    module Ext::Helper
      def self.eval_keywords: (Integer, ?Integer, mult: Integer, ?bonus: Integer, ?flag_opt: bool?) -> Integer
      def self.classify_score: (Integer) -> String
      def self.check_strings: (String) -> bool
      def self.array_ops: (Array[Integer], Array[ExtItem], Array[Integer?]) -> Integer
      def self.narrow_item: (ExtItem?, Integer) -> Integer
      def self.narrow_else: (ExtItem?) -> Integer
      def self.use_keywords: (Integer) -> Integer
      def self.format_summary: (Integer, bool, String) -> String
      def self.opt_if_grade: (Integer) -> String?
      def self.parity_and_flatten: (Integer, Array[Integer]) -> Integer
    end
  RBS

  # Also test ActionPolicy alias_rule on a class
  alias_rb = File.join(dir, "alias_policy.rb")
  alias_rbs = File.join(dir, "alias_policy.rbs")
  File.write(alias_rb, <<~'RUBY')
    class AliasPolicy
      alias_rule :create?, :update?, :destroy?, to: :manage?

      def manage?
        admin
      end
    end
  RUBY
  File.write(alias_rbs, <<~'RBS')
    class AliasPolicy
      attr_reader admin: bool
      def manage?: () -> bool
      def create?: () -> bool
      def update?: () -> bool
      def destroy?: () -> bool
    end
  RBS
  status, stdout, stderr = import_ruby(alias_rb, alias_rbs, "--methods", "manage?,create?,update?,destroy?")
  assert_true(status.success?, "ActionPolicy alias_rule imported: #{stderr}")
  File.write(File.join(dir, "AliasPolicy.lean"), stdout)
  compile_lean!(File.join(dir, "AliasPolicy.lean"))

  # Separate ExtItem and Ext::Helper into two files cleanly
  ext_item_rb = File.join(dir, "ext_item.rb")
  ext_helper_rb = File.join(dir, "ext_helper.rb")
  File.write(ext_item_rb, <<~'RUBY')
    class ExtItem
      def active?
        flag
      end

      def maybe_score
        score_opt
      end
    end
  RUBY
  File.write(ext_helper_rb, <<~'RUBY')
    module Ext::Helper
      PREFIX = "site_".freeze
      VALID_RANGE = 10..20
      REGEX_UNSUPPORTED = /\Afoo\z/

      private

      class << self
        def eval_keywords(a, b = 5, mult:, bonus: 1, flag_opt: nil)
          x = a + b
          x *= mult
          x += bonus
          flag_opt ||= (x > 20)
          flag_opt ? x : (x + 1)
        end

        def classify_score(n)
          case n
          when VALID_RANGE
            "in"
          when 0...10
            "low"
          else
            n.between?(21, 30) ? "mid" : "other"
          end
        end

        def check_strings(s)
          !s.empty? && s.start_with?(PREFIX, "workspace_") && s.end_with?("_ok") && s.include?("core")
        end

        def array_ops(xs, items, opt_items)
          clean = opt_items.compact.uniq
          last_v = clean.last
          last_bonus = last_v.nil? ? 0 : last_v
          filtered = items.filter_map(&:maybe_score)
          total = xs.uniq.sum + items.select(&:active?).sum(&:score) + filtered.sum(last_bonus)
          total
        end

        def narrow_item(item, fallback)
          return fallback unless item.present?

          if item.active?
            item.score + 100
          else
            item.score
          end
        end

        def narrow_else(item)
          if item.nil?
            -1
          else
            item.score * 2
          end
        end

        def use_keywords(a)
          eval_keywords(a, bonus: 3, mult: 2) + eval_keywords(a, 10, mult: 3)
        end

        def format_summary(n, active, tag)
          "user_#{n}_#{active}_#{tag.to_s}"
        end

        def opt_if_grade(n)
          case
          when n >= 90, n == 89
            "A"
          when n >= 60
            if n >= 75
              "B"
            end
          end
        end

        def parity_and_flatten(n, xs)
          flat = xs.map { |x| [x, x + 1] }.flatten
          if n.even?
            flat.sum + (n.odd? ? 100 : 1)
          else
            flat.size + (n.odd? ? 10 : 0)
          end
        end
      end
    end
  RUBY
  ext_lean, stderr, status = Open3.capture3(
    elan_env, "lake", "exe", "lean_ruby", "import-ruby",
    "--source", ext_item_rb, "--source", ext_helper_rb,
    "--rbs", ext_rbs,
    "--methods", "ExtItem:active?,maybe_score",
    "--namespace", "Ext",
    chdir: ROOT
  )
  assert_true(status.success?, "extended Ruby features imported cleanly: #{stderr}")
  File.write(File.join(dir, "ExtFeatures.lean"), ext_lean)
  compile_lean!(File.join(dir, "ExtFeatures.lean"))

  # Differential execution against real Ruby 3.4!
  module Ext; end
  load ext_item_rb
  load ext_helper_rb
  ExtItemRuby = Struct.new(:id, :flag, :score, :score_opt) do
    def active? = flag
    def maybe_score = score_opt
  end
  # Run differential test vectors for all 7 methods
  kw_vectors = [[-20, 0, 2, 0], [0, 5, 3, 1], [10, -2, -1, 7], [5, 10, 4, 2]]
  score_vectors = [-5, 0, 5, 9, 10, 15, 20, 21, 25, 30, 31]
  str_vectors = ["", "site_core_ok", "workspace_core_ok", "site_nope_ok", "workspace_core_no", "other_core_ok"]
  arr_vectors = [
    [[], [], []],
    [[1, 2, 1, 3], [[1, true, 10, nil], [2, false, 20, 5], [3, true, 30, 15]], [nil, 4, 4, nil, 9]],
    [[5, 5], [[1, false, 7, nil]], [nil, nil]]
  ]
  narrow_vectors = [
    [nil, 42],
    [[1, true, 10, nil], 42],
    [[2, false, 15, 5], 42]
  ]

  lean_mk_item = ->(arr) { arr.nil? ? "none" : "(some { id := #{arr[0]}, flag := #{arr[1]}, score := #{arr[2]}, score_opt := #{arr[3].nil? ? "none" : "(some #{arr[3]})"} })" }
  lean_mk_raw_item = ->(arr) { "{ id := #{arr[0]}, flag := #{arr[1]}, score := #{arr[2]}, score_opt := #{arr[3].nil? ? "none" : "(some #{arr[3]})"} }" }
  ruby_mk_item = ->(arr) { arr.nil? ? nil : ExtItemRuby.new(*arr) }

  expected_out = []
  lean_calls = []

  kw_vectors.each do |a, b, m, bonus|
    expected_out << Ext::Helper.eval_keywords(a, b, mult: m, bonus: bonus).to_s
    lean_calls << "Ext.Helper.eval_keywords (#{a} : Int) (#{b} : Int) (#{m} : Int) (#{bonus} : Int) none"
    expected_out << Ext::Helper.eval_keywords(a, b, mult: m, bonus: bonus, flag_opt: false).to_s
    lean_calls << "Ext.Helper.eval_keywords (#{a} : Int) (#{b} : Int) (#{m} : Int) (#{bonus} : Int) (some false)"
    expected_out << Ext::Helper.use_keywords(a).to_s
    lean_calls << "Ext.Helper.use_keywords (#{a} : Int)"
  end
  score_vectors.each do |n|
    expected_out << Ext::Helper.classify_score(n)
    lean_calls << "Ext.Helper.classify_score (#{n} : Int)"
  end
  str_vectors.each do |s|
    expected_out << Ext::Helper.check_strings(s).to_s
    lean_calls << "Ext.Helper.check_strings #{s.inspect}"
  end
  arr_vectors.each do |xs, items, opt_items|
    r_items = items.map(&ruby_mk_item)
    expected_out << Ext::Helper.array_ops(xs, r_items, opt_items).to_s
    l_xs = "[#{xs.map { |v| "(#{v} : Int)" }.join(", ")}]"
    l_items = "[#{items.map(&lean_mk_raw_item).join(", ")}]"
    l_opts = "[#{opt_items.map { |v| v.nil? ? "none" : "(some (#{v} : Int))" }.join(", ")}]"
    lean_calls << "Ext.Helper.array_ops #{l_xs} #{l_items} #{l_opts}"
  end
  narrow_vectors.each do |item, fb|
    r_item = ruby_mk_item.call(item)
    expected_out << Ext::Helper.narrow_item(r_item, fb).to_s
    expected_out << Ext::Helper.narrow_else(r_item).to_s
    l_item = lean_mk_item.call(item)
    lean_calls << "Ext.Helper.narrow_item #{l_item} (#{fb} : Int)"
    lean_calls << "Ext.Helper.narrow_else #{l_item}"
  end
  [-42, 0, 10**18, -(10**18)].each do |num|
    [true, false].each do |flag|
      ["ok", "é😀"].each do |tag|
        expected_out << Ext::Helper.format_summary(num, flag, tag)
        lean_calls << "Ext.Helper.format_summary (#{num} : Int) #{flag} #{tag.inspect}"
      end
    end
  end
  [40, 60, 74, 75, 89, 90, 100].each do |grade_n|
    gv = Ext::Helper.opt_if_grade(grade_n)
    expected_out << (gv.nil? ? "none" : "(some #{gv})")
    lean_calls << "Ext.Helper.opt_if_grade (#{grade_n} : Int)"
  end
  [-7, -4, -1, 0, 1, 2, 13].each do |pn|
    [[], [1, -2], [3, 4, 5]].each do |xs|
      expected_out << Ext::Helper.parity_and_flatten(pn, xs).to_s
      l_xs = "[#{xs.map { |v| "(#{v} : Int)" }.join(", ")}]"
      lean_calls << "Ext.Helper.parity_and_flatten (#{pn} : Int) #{l_xs}"
    end
  end

  driver_path = File.join(dir, "ext_driver.lean")
  File.write(driver_path, "#{ext_lean}\ndef main : IO Unit := do\n#{lean_calls.map { |c| "  IO.println (toString (#{c}))\n" }.join}")
  lean_out, lean_err, lean_status = Open3.capture3(elan_env, "lake", "env", "lean", "--run", driver_path, chdir: ROOT)
  raise "extended features driver failed:\n#{lean_err}#{lean_out}" unless lean_status.success?
  assert_eq(expected_out, lean_out.lines.map(&:chomp), "all extended Ruby syntax & semantics agree with Ruby")

  # Verify new rejection boundaries
  bad_cases = [
    ["rest positional arg", "def self.f(*xs)\n    0\n  end", "(*Integer) -> Integer"],
    ["keyword rest arg", "def self.f(**kw)\n    0\n  end", "(**Integer) -> Integer"],
    ["endless range", "def self.f(x)\n    (1..).cover?(x)\n  end", "(Integer) -> bool"],
    ["arbitrary block arg", "def self.f(xs, &b)\n    xs.map(&b).size\n  end", "(Array[Integer]) -> Integer"],
    ["multi-stmt string interpolation", "def self.f(x)\n    \"\#{y = x + 1; y}\"\n  end", "(Integer) -> String"],
    ["non-optional case without predicate or else", "def self.f(x)\n    case\n    when x > 0 then 1\n    end\n  end", "(Integer) -> Integer"]
  ]
  bad_cases.each_with_index do |(label, body, sig), idx|
    s_rb = File.join(dir, "ext_bad#{idx}.rb")
    s_rbs = File.join(dir, "ext_bad#{idx}.rbs")
    File.write(s_rb, "module ExtBad\n  #{body}\nend\n")
    File.write(s_rbs, "module ExtBad\n  def self.f: #{sig}\nend\n")
    st, out, _err = import_ruby(s_rb, s_rbs)
    assert_true(!st.success? && out.empty?, "#{label}: rejected cleanly")
  end

  total_vectors += expected_out.size
end

Dir.mktmpdir do |dir|
  source = File.join(dir, "truthiness_regression.rb")
  types = File.join(dir, "truthiness_regression.rbs")
  File.write(source, <<~RUBY)
    class TruthinessRegression
      def self.any_truthy(values) = values.any?
      def self.none_truthy(values) = values.none?
      def self.optional_any(values) = values.any?
      def self.optional_none(values) = values.none?
      def self.present(values) = values.present?
      def self.blank(values) = values.blank?
      def self.blank_guard(values)
        return true if values.blank?

        false
      end
    end
  RUBY
  File.write(types, <<~RBS)
    class TruthinessRegression
      def self.any_truthy: (Array[bool]) -> bool
      def self.none_truthy: (Array[bool]) -> bool
      def self.optional_any: (Array[bool?]) -> bool
      def self.optional_none: (Array[bool?]) -> bool
      def self.present: (Array[Integer]?) -> bool
      def self.blank: (Array[Integer]?) -> bool
      def self.blank_guard: (Array[Integer]?) -> bool
    end
  RBS
  load source
  cases = [
    [%w[any_truthy none_truthy], [[[], "[]"], [[false], "[false]"], [[false, true], "[false, true]"]]],
    [%w[optional_any optional_none], [[[], "[]"], [[nil, false], "[none, some false]"], [[false, true], "[some false, some true]"]]],
    [%w[present blank blank_guard], [[nil, "none"], [[], "(some [])"], [[0], "(some [0])"]]]
  ]
  methods = cases.flat_map(&:first)
  status, generated, error = import_ruby(source, types, "--methods", methods.join(","))
  assert_true(status.success?, "import truthiness regression: #{error}")
  lines = cases.flat_map do |names, vectors|
    names.product(vectors).map do |name, (ruby_value, lean_value)|
      actual = TruthinessRegression.public_send(name, ruby_value)
      "example : TruthinessRegression.#{name} #{lean_value} = #{actual} := by decide"
    end
  end
  lean = File.join(dir, "TruthinessRegression.lean")
  File.write(lean, "#{generated}\n#{lines.join("\n")}\n")
  compile_lean!(lean)
  assert_true(true, "#{lines.size} Ruby/Lean truthiness regression vectors")
end

Dir.mktmpdir do |dir|
  source = File.join(dir, "relation_regression.rb")
  types = File.join(dir, "relation_regression.rbs")
  {
    "distinct" => "rows.distinct.count",
    "order" => "rows.order(:id).count",
    "reorder" => "rows.reorder(:id).count"
  }.each do |operation, expression|
    File.write(source, "class RelationRegression\n  def self.probe(rows) = #{expression}\nend\n")
    File.write(types, "class RelationRegression\n  def self.probe: (Array[Integer]) -> Integer\nend\n")
    status, _, error = import_ruby(source, types, "--methods", "probe")
    assert_true(!status.success? && error.include?("`#{operation}` changes relation multiplicity or order"),
                "reject unmodeled relation #{operation}: #{error}")
  end
end

Dir.mktmpdir do |dir|
  source = File.join(dir, "string_predicates_regression.rb")
  types = File.join(dir, "string_predicates_regression.rbs")
  File.write(source, <<~RUBY)
    class StringPredicatesImport
      def self.prefix(value, needle) = value.start_with?(needle)
      def self.suffix(value, needle) = value.end_with?(needle)
      def self.contains(value, needle) = value.include?(needle)
    end
  RUBY
  File.write(types, <<~RBS)
    class StringPredicatesImport
      def self.prefix: (String, String) -> bool
      def self.suffix: (String, String) -> bool
      def self.contains: (String, String) -> bool
    end
  RBS
  load source
  status, generated, error = import_ruby(source, types, "--methods", "prefix,suffix,contains")
  assert_true(status.success?, "import string predicates: #{error}")
  cases = {
    "prefix" => [["alpha", "al"], ["alpha", "β"], ["alpha", ""]],
    "suffix" => [["café", "fé"], ["café", "fa"], ["alpha", ""]],
    "contains" => [["aλpha", "λp"], ["aλpha", "λx"], ["alpha", ""]]
  }
  examples = cases.flat_map do |method, vectors|
    vectors.map do |value, needle|
      expected = StringPredicatesImport.public_send(method, value, needle)
      "example : StringPredicatesImport.#{method} #{value.dump} #{needle.dump} = #{expected} := by native_decide"
    end
  end
  lean = File.join(dir, "StringPredicatesImport.lean")
  File.write(lean, "#{generated}\n#{examples.join("\n")}\n")
  compile_lean!(lean)
  assert_true(true, "#{examples.size} independent Ruby/Lean string predicate values, including Unicode and empty needles")
end

Dir.mktmpdir do |dir|
  source = File.join(dir, "new_features_regression.rb")
  types = File.join(dir, "new_features_regression.rbs")
  # Prism's implicit `it` block parameter is Ruby 3.4 syntax. Older supported
  # Rubies still run the rest of this regression using an explicit parameter.
  it_any_block = if Gem::Version.new(RUBY_VERSION) >= Gem::Version.new("3.4")
                   "{ it > 2 }"
                 else
                   "{ |it| it > 2 }"
                 end
  File.write(source, <<~RUBY)
    class NewFeaturesRegression
      def self.it_any(xs) = xs.any? #{it_any_block}
      def self.num_map(xs) = xs.map { _1 * 2 }
      def self.int_str(n) = n.to_s
      def self.bool_str(b) = b.to_s
      def self.rev_ints(xs) = xs.reverse
      def self.join_bare(xs) = xs.join
      def self.join_sep(xs, sep) = xs.join(sep)
      def self.arr_excl(xs, x) = xs.exclude?(x)
      def self.lit_excl(x) = [1, 3, 5].exclude?(x)
      def self.range_excl_inc(x) = (1..5).exclude?(x)
      def self.range_excl_exc(x) = (1...5).exclude?(x)
      def self.range_cover_exc(x) = (200...300).cover?(x)
      def self.safe_map(xs) = xs&.map { _1 + 1 }
      def self.safe_any(xs) = xs&.any?(&:even?)
      def self.safe_find(xs) = xs&.find { |x| x > 2 }
      def self.compact_ints(xs) = xs.compact
      def self.first_optional(xs) = xs.first
    end
  RUBY
  File.write(types, <<~RBS)
    class NewFeaturesRegression
      def self.it_any: (Array[Integer]) -> bool
      def self.num_map: (Array[Integer]) -> Array[Integer]
      def self.int_str: (Integer) -> String
      def self.bool_str: (bool) -> String
      def self.rev_ints: (Array[Integer]) -> Array[Integer]
      def self.join_bare: (Array[String]) -> String
      def self.join_sep: (Array[String], String) -> String
      def self.arr_excl: (Array[Integer], Integer) -> bool
      def self.lit_excl: (Integer) -> bool
      def self.range_excl_inc: (Integer) -> bool
      def self.range_excl_exc: (Integer) -> bool
      def self.range_cover_exc: (Integer) -> bool
      def self.safe_map: (Array[Integer]?) -> Array[Integer]?
      def self.safe_any: (Array[Integer]?) -> bool?
      def self.safe_find: (Array[Integer]?) -> Integer?
      def self.compact_ints: (Array[Integer?]) -> Array[Integer]
      def self.first_optional: (Array[Integer?]) -> Integer?
    end
  RBS
  load source
  status, generated, error = import_ruby(
    source, types, "--methods",
    "it_any,num_map,int_str,bool_str,rev_ints,join_bare,join_sep,arr_excl,lit_excl,range_excl_inc,range_excl_exc,range_cover_exc,safe_map,safe_any,safe_find,compact_ints,first_optional"
  )
  assert_true(status.success?, "import new features regression: #{error}")
  vectors = [
    ["it_any", [[[], "[]"], [[1, 2], "[1, 2]"], [[1, 3], "[1, 3]"]]],
    ["num_map", [[[], "[]"], [[-2, 0, 5], "[-2, 0, 5]"]]],
    ["int_str", [[-12, "(-12)"], [0, "0"], [42, "42"]]],
    ["bool_str", [[true, "true"], [false, "false"]]],
    ["rev_ints", [[[], "[]"], [[1, 2, 3], "[1, 2, 3]"]]],
    ["join_bare", [[[], "[]"], [["a"], "[\"a\"]"], [["a", "b", "c"], "[\"a\", \"b\", \"c\"]"]]],
    ["arr_excl", [[[[1, 2], 2], "[1, 2] 2"], [[[1, 2], 3], "[1, 2] 3"], [[[], 1], "[] 1"]]],
    ["lit_excl", [[0, "0"], [1, "1"], [2, "2"], [5, "5"]]],
    ["range_excl_inc", [[0, "0"], [1, "1"], [5, "5"], [6, "6"]]],
    ["range_excl_exc", [[0, "0"], [1, "1"], [4, "4"], [5, "5"]]],
    ["range_cover_exc", [[199, "199"], [200, "200"], [299, "299"], [300, "300"]]]
  ]
  checks = []
  checks << "theorem range_cover_exc_spec (x : Int) : NewFeaturesRegression.range_cover_exc x = (decide (200 ≤ x) && decide (x < 300)) := rfl"
  vectors.each do |name, rows|
    rows.each do |r_arg, l_arg|
      actual = r_arg.is_a?(Array) && name == "arr_excl" ? NewFeaturesRegression.public_send(name, *r_arg) : NewFeaturesRegression.public_send(name, r_arg)
      lean_actual = actual.is_a?(Array) ? actual.inspect : actual.inspect
      checks << "example : NewFeaturesRegression.#{name} #{l_arg} = #{lean_actual} := by decide"
    end
  end
  [
    ["safe_map", [[nil, "none"], [[], "(some [])"], [[1, 4], "(some [1, 4])"]]],
    ["safe_any", [[nil, "none"], [[], "(some [])"], [[1, 3], "(some [1, 3])"], [[1, 4], "(some [1, 4])"]]],
    ["safe_find", [[nil, "none"], [[1, 2], "(some [1, 2])"], [[1, 5, 2], "(some [1, 5, 2])"]]],
    ["compact_ints", [[[], "[]"], [[nil, nil], "[none, none]"], [[1, nil, -3, nil, 2], "[some 1, none, some (-3), none, some 2]"]]]
  ].each do |name, rows|
    rows.each do |r_arg, l_arg|
      actual = NewFeaturesRegression.public_send(name, r_arg)
      lean_val = actual.nil? ? "none" : (name == "safe_map" || name == "compact_ints" ? actual.inspect : (name == "safe_find" ? "(some #{actual < 0 ? "(#{actual})" : actual})" : "(some #{actual})"))
      lean_val = "(some #{actual.inspect})" if name == "safe_map" && !actual.nil?
      checks << "example : NewFeaturesRegression.#{name} #{l_arg} = #{lean_val} := by decide"
    end
  end
  [[[], "[]"], [[nil, 2], "[none, some 2]"], [[7, nil], "[some 7, none]"]].each do |ruby_arg, lean_arg|
    actual = NewFeaturesRegression.first_optional(ruby_arg)
    lean_val = actual.nil? ? "none" : "(some #{actual})"
    checks << "example : NewFeaturesRegression.first_optional #{lean_arg} = #{lean_val} := by decide"
  end
  [[[], ","], [["a"], ","], [["a", "b", "c"], "::"]].each do |xs, sep|
    actual = NewFeaturesRegression.join_sep(xs, sep)
    checks << "example : NewFeaturesRegression.join_sep #{xs.inspect} #{sep.inspect} = #{actual.inspect} := by decide"
  end
  lean = File.join(dir, "NewFeaturesRegression.lean")
  File.write(lean, "#{generated}\n#{checks.join("\n")}\n")
  compile_lean!(lean)
  total_vectors += checks.size
  assert_true(true, "#{checks.size} Ruby/Lean new-feature differential vectors")

  bad_num_rb = File.join(dir, "bad_num.rb")
  bad_num_rbs = File.join(dir, "bad_num.rbs")
  File.write(bad_num_rb, "class BadNum\n  def self.f(xs) = xs.any? { _2 > 0 }\nend\n")
  File.write(bad_num_rbs, "class BadNum\n  def self.f: (Array[Integer]) -> bool\nend\n")
  st, out, _ = import_ruby(bad_num_rb, bad_num_rbs, "--methods", "f")
  assert_true(!st.success? && out.empty?, "reject numbered parameter _2 cleanly")
end

Dir.mktmpdir("lean-ruby-suffix-") do |dir|
  source = File.join(dir, "suffix.rb")
  types = File.join(dir, "suffix.rbs")
  File.write(source, <<~RUBY)
    class SuffixFeature
      def self.strip(value) = value.gsub(/\\(UNIT\\)\\z/, "")
    end
  RUBY
  File.write(types, <<~RBS)
    class SuffixFeature
      def self.strip: (String) -> String
    end
  RBS
  status, generated, error = import_ruby(source, types, "--methods", "strip")
  assert_true(status.success?, "import end-anchored literal gsub: #{error}")
  expected = <<~LEAN
    example (value : String) : SuffixFeature.strip value =
    (if String.endsWith value "(UNIT)" then (String.dropEnd value "(UNIT)".length).toString else value) := by rfl
    example : SuffixFeature.strip "Widget(UNIT)" = "Widget" := by native_decide
    example : SuffixFeature.strip "(UNIT)" = "" := by native_decide
    example : SuffixFeature.strip "Widget" = "Widget" := by native_decide
    example : SuffixFeature.strip "Widget(UNIT)(UNIT)" = "Widget(UNIT)" := by native_decide
  LEAN
  lean = File.join(dir, "SuffixFeature.lean")
  File.write(lean, "#{generated}\n#{expected}")
  compile_lean!(lean)
  assert_true(true, "gsub suffix examples and universal defining property compile")
  load source
  {
    "Widget(UNIT)" => "Widget",
    "(UNIT)" => "",
    "Widget" => "Widget",
    "Widget(UNIT)(UNIT)" => "Widget(UNIT)"
  }.each do |input, output|
    assert_eq(output, SuffixFeature.strip(input), "MRI end-anchored suffix gsub #{input.inspect}")
  end

  File.write(source, "class SuffixFeature; def self.strip(value) = value.gsub(/UNIT/, \"\"); end\n")
  st, out, _ = import_ruby(source, types, "--methods", "strip")
  assert_true(!st.success? && out.empty?, "reject non-end-anchored regex gsub")
  File.write(source, "class SuffixFeature; def self.strip(value) = value.gsub(/UNIT\\z/i, \"\"); end\n")
  st, out, _ = import_ruby(source, types, "--methods", "strip")
  assert_true(!st.success? && out.empty?, "reject regexp options instead of dropping case-insensitivity")
  File.write(source, "class SuffixFeature; def self.strip(value) = value.gsub(/UNIT\\z/, \"x\"); end\n")
  st, out, _ = import_ruby(source, types, "--methods", "strip")
  assert_true(!st.success? && out.empty?, "reject nonempty gsub replacements")
end

Dir.mktmpdir("lean-ruby-blank-") do |dir|
  source = File.join(dir, "string_blank_boundary.rb")
  types = File.join(dir, "string_blank_boundary.rbs")
  File.write(source, <<~RUBY)
    class StringBlankFeature
      def self.is_blank(value) = value.blank?
      def self.is_present(value) = value.present?
      def self.optional_present(value) = value.present?
      def self.presence(value) = value.presence
      def self.join_nonblank(parts) = parts.grep(String).compact_blank.join(" ").presence
      def self.join_if_complete_or_missing_default(parts, default)
        if parts.size == 2 || default.nil?
          parts.join(" ").presence
        else
          nil
        end
      end
      def self.conditional_local(parts, enabled)
        preferred = parts.join(" ").presence if enabled
        preferred
      end
    end
  RUBY
  File.write(types, <<~RBS)
    class StringBlankFeature
      def self.is_blank: (String) -> bool
      def self.is_present: (String) -> bool
      def self.optional_present: (String?) -> bool
      def self.presence: (String) -> String?
      def self.join_nonblank: (Array[String?]) -> String?
      def self.join_if_complete_or_missing_default: (Array[String], String?) -> String?
      def self.conditional_local: (Array[String], bool) -> String?
    end
  RBS
  status, generated, error = import_ruby(source, types, "--methods", "is_blank,is_present,optional_present,presence,join_nonblank,join_if_complete_or_missing_default,conditional_local")
  assert_true(status.success?, "import Rails blank/presence string boundary: #{error}")
  proofs = <<~LEAN
    theorem join_nonblank_never_returns_blank (parts : List (Option String)) (value : String)
        (h : StringBlankFeature.join_nonblank parts = some value) :
        StringBlankFeature.is_blank value = false := by
      unfold StringBlankFeature.join_nonblank at h
      split at h <;> simp_all [StringBlankFeature.is_blank]

    example : StringBlankFeature.is_blank "" = true := by native_decide
    example : StringBlankFeature.is_blank " \t\n" = true := by native_decide
    example : StringBlankFeature.is_blank "\u{0085}" = true := by native_decide
    example : StringBlankFeature.is_blank "\u{00a0}" = true := by native_decide
    example : StringBlankFeature.is_blank "\u{3000}" = true := by native_decide
    example : StringBlankFeature.is_blank " alpha " = false := by native_decide
    example : StringBlankFeature.is_present "" = false := by native_decide
    example : StringBlankFeature.is_present "alpha" = true := by native_decide
    example : StringBlankFeature.optional_present none = false := by native_decide
    example : StringBlankFeature.optional_present (some "　") = false := by native_decide
    example : StringBlankFeature.optional_present (some "alpha") = true := by native_decide
    example : StringBlankFeature.presence "　" = none := by native_decide
    example : StringBlankFeature.presence "alpha" = some "alpha" := by native_decide
    example : StringBlankFeature.join_nonblank [none, some "alpha", some ""] = some "alpha" := by native_decide
    example : StringBlankFeature.join_nonblank [some "　", none] = none := by native_decide
    example : StringBlankFeature.join_if_complete_or_missing_default ["second"] none = some "second" := by native_decide
    example : StringBlankFeature.join_if_complete_or_missing_default ["first", "second"] (some "default") = some "first second" := by native_decide
    example : StringBlankFeature.join_if_complete_or_missing_default ["first"] (some "default") = none := by native_decide
    example : StringBlankFeature.join_if_complete_or_missing_default [] none = none := by native_decide
    example : StringBlankFeature.conditional_local ["value"] true = some "value" := by native_decide
    example : StringBlankFeature.conditional_local ["value"] false = none := by native_decide
  LEAN
  lean = File.join(dir, "StringBlankFeature.lean")
  File.write(lean, "#{generated}\n#{proofs}")
  compile_lean!(lean)
  load source
  ["", " \t\n", "\u0085", "\u00a0", "　"].each do |value|
    assert_eq(true, StringBlankFeature.is_blank(value), "MRI ActiveSupport whitespace #{value.inspect}")
  end
  assert_eq(false, StringBlankFeature.is_blank(" alpha "), "MRI keeps non-whitespace text present")
  assert_eq(false, StringBlankFeature.is_present(""), "MRI String#present? rejects empty")
  assert_eq(false, StringBlankFeature.optional_present(nil), "MRI nullable String#present? rejects nil")
  assert_eq(false, StringBlankFeature.optional_present("　"), "MRI nullable String#present? rejects Unicode blank")
  assert_eq(true, StringBlankFeature.optional_present("alpha"), "MRI nullable String#present? keeps content")
  assert_eq(nil, StringBlankFeature.presence("　"), "MRI String#presence drops Unicode blank")
  assert_eq("alpha", StringBlankFeature.presence("alpha"), "MRI String#presence keeps content")
  assert_eq("alpha", StringBlankFeature.join_nonblank([nil, "alpha", ""]), "MRI join keeps nonblank part")
  assert_eq(nil, StringBlankFeature.join_nonblank(["　", nil]), "MRI join drops blank-only parts")
  assert_eq("second", StringBlankFeature.join_if_complete_or_missing_default(["second"], nil), "MRI uses lone value without default")
  assert_eq("first second", StringBlankFeature.join_if_complete_or_missing_default(["first", "second"], "default"), "MRI joins a complete pair")
  assert_eq(nil, StringBlankFeature.join_if_complete_or_missing_default(["first"], "default"), "MRI omits incomplete pair when default exists")
  assert_eq(nil, StringBlankFeature.join_if_complete_or_missing_default([], nil), "MRI presence drops empty joined value")
  assert_eq("value", StringBlankFeature.conditional_local(["value"], true), "MRI conditional local receives assigned value")
  assert_eq(nil, StringBlankFeature.conditional_local(["value"], false), "MRI skipped conditional local reads as nil")
  assert_true(true, "blank?/presence/compact_blank imported Lean properties compile for every input")
end

Dir.mktmpdir("lean-ruby-date-") do |dir|
  require "date"
  class Date
    def tomorrow = next_day
    def yesterday = prev_day
    def ajd_numerator = ajd.numerator
    def ajd_denominator = ajd.denominator
  end
  source = File.join(dir, "date_window.rb")
  types = File.join(dir, "date_window.rbs")
  File.write(source, <<~RUBY)
    class DateWindowFeature
      def self.valid_on?(valid_from, valid_to, date)
        valid_from <= date && date < valid_to
      end
      def self.in_window?(date, valid_from, valid_to) = date.between?(valid_from, valid_to)
      def self.tomorrow(date) = date.tomorrow
      def self.yesterday(date) = date.yesterday
      def self.shift(date, days) = date + days
      def self.retreat(date, days) = date - days
      def self.sorted_dates(dates) = dates.compact.sort
      def self.sum_date_numerators(dates)
        total = 0
        dates.each do |date|
          total = total + date.ajd_numerator
        end
        total
      end
      def self.sum_dates_from(dates, threshold)
        total = 0
        dates.each do |date|
          next unless date.ajd_numerator >= threshold
          total = total + date.ajd_numerator
        end
        total
      end
      def self.date_stats(dates)
        total = 0
        count = 0
        dates.each do |date|
          total = total + date.ajd_numerator
          count = count + 1
        end
        [total, count]
      end
    end
  RUBY
  File.write(types, <<~RBS)
    class DateWindowFeature
      def self.valid_on?: (Date, Date, Date) -> bool
      def self.in_window?: (Date, Date, Date) -> bool
      def self.tomorrow: (Date) -> Date
      def self.yesterday: (Date) -> Date
      def self.shift: (Date, Integer) -> Date
      def self.retreat: (Date, Integer) -> Date
      def self.sorted_dates: (Array[Date?]) -> Array[Date]
      def self.sum_date_numerators: (Array[Date]) -> Integer
      def self.sum_dates_from: (Array[Date], Integer) -> Integer
      def self.date_stats: (Array[Date]) -> Array[Integer]
    end
  RBS
  status, generated, error = import_ruby(source, types, "--methods", "valid_on?,in_window?,tomorrow,yesterday,shift,retreat,sorted_dates,sum_date_numerators,sum_dates_from,date_stats")
  assert_true(status.success?, "import Date interval comparison: #{error}")
  date_insert_helper = generated[/^def (__date_insert_\d+_\d+)/, 1]
  date_sort_helper = generated[/^def (__date_sort_\d+_\d+)/, 1]
  date_compact_helper = generated[/^def (__compact_\d+_\d+)/, 1]
  date_each_helpers = generated.scan(/^def (__each_fold_\d+_\d+)/).flatten
  date_each_helper = date_each_helpers[0]
  date_guarded_each_helper = date_each_helpers[1]
  date_pair_each_helper = date_each_helpers[2]
  assert_true([date_insert_helper, date_sort_helper, date_compact_helper, date_each_helper, date_guarded_each_helper, date_pair_each_helper].all?, "Date compact/sort/fold helpers are generated")
  proofs = <<~LEAN
    open DateWindowFeature

    theorem valid_on_implies_lower_bound (lo hi date : RubyDateValue)
        (h : valid_on lo hi date = true) :
        (0 < lo.ajd_denominator) → (0 < date.ajd_denominator) →
        lo.ajd_numerator * date.ajd_denominator <= date.ajd_numerator * lo.ajd_denominator := by
      unfold valid_on at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      intro _ _
      exact h.1

    theorem valid_on_implies_exclusive_upper_bound (lo hi date : RubyDateValue)
        (h : valid_on lo hi date = true) :
        (0 < hi.ajd_denominator) → (0 < date.ajd_denominator) →
        date.ajd_numerator * hi.ajd_denominator < hi.ajd_numerator * date.ajd_denominator := by
      unfold valid_on at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      intro _ _
      exact h.2

    theorem tomorrow_advances_one_day (date : RubyDateValue) :
        (tomorrow date).ajd_numerator = date.ajd_numerator + date.ajd_denominator := by
      simp [tomorrow]

    theorem yesterday_recedes_one_day (date : RubyDateValue) :
        (yesterday date).ajd_numerator = date.ajd_numerator - date.ajd_denominator := by
      simp [yesterday]

    theorem shifting_preserves_ajd_denominator (date : RubyDateValue) (days : Int) :
        (shift date days).ajd_denominator = date.ajd_denominator := by simp [shift]

    theorem shifting_advances_exact_days (date : RubyDateValue) (days : Int) :
        (shift date days).ajd_numerator = date.ajd_numerator + days * date.ajd_denominator := by
      simp [shift]

    theorem retreating_recedes_exact_days (date : RubyDateValue) (days : Int) :
        (retreat date days).ajd_numerator = date.ajd_numerator - days * date.ajd_denominator := by
      simp [retreat]

    theorem between_includes_both_bounds (date lo hi : RubyDateValue)
        (h : in_window date lo hi = true) :
        (0 < date.ajd_denominator) → (0 < lo.ajd_denominator) →
        (0 < hi.ajd_denominator) →
        lo.ajd_numerator * date.ajd_denominator <= date.ajd_numerator * lo.ajd_denominator ∧
        date.ajd_numerator * hi.ajd_denominator <= hi.ajd_numerator * date.ajd_denominator := by
      unfold in_window at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact fun _ _ _ => h

    theorem date_insert_increases_length_by_one (date : RubyDateValue) (dates : List RubyDateValue) :
        (#{date_insert_helper} date dates).length = dates.length + 1 := by
      induction dates with
      | nil => simp [#{date_insert_helper}]
      | cons head tail ih =>
          simp only [#{date_insert_helper}]
          split <;> simp [ih, Nat.add_assoc]

    theorem date_sort_preserves_length (dates : List RubyDateValue) :
        (#{date_sort_helper} dates).length = dates.length := by
      induction dates with
      | nil => rfl
      | cons head tail ih =>
          simp only [#{date_sort_helper}]
          rw [date_insert_increases_length_by_one]
          simp [ih]

    theorem date_compact_preserves_present_count (dates : List (Option RubyDateValue)) :
        (#{date_compact_helper} dates).length = (dates.filterMap id).length := by
      induction dates with
      | nil => rfl
      | cons head tail ih =>
          cases head <;> simp [#{date_compact_helper}, ih]

    theorem sorted_dates_preserves_present_count (dates : List (Option RubyDateValue)) :
        (sorted_dates dates).length = (dates.filterMap id).length := by
      unfold sorted_dates
      rw [date_sort_preserves_length, date_compact_preserves_present_count]

    def expected_date_numerator_sum : List RubyDateValue → Int
      | [] => 0
      | date :: dates => date.ajd_numerator + expected_date_numerator_sum dates

    theorem each_accumulator_matches_recursive_sum (dates : List RubyDateValue) (acc : Int) :
        #{date_each_helper} dates acc = acc + expected_date_numerator_sum dates := by
      induction dates generalizing acc with
      | nil => simp [#{date_each_helper}, expected_date_numerator_sum]
      | cons date dates ih =>
          simp only [#{date_each_helper}, expected_date_numerator_sum]
          rw [ih (acc + date.ajd_numerator)]
          exact Int.add_assoc _ _ _

    theorem sum_date_numerators_matches_recursive_sum (dates : List RubyDateValue) :
        sum_date_numerators dates = expected_date_numerator_sum dates := by
      simp [sum_date_numerators, each_accumulator_matches_recursive_sum]

    def expected_date_numerator_sum_from (threshold : Int) : List RubyDateValue → Int
      | [] => 0
      | date :: dates =>
          if threshold <= date.ajd_numerator then
            date.ajd_numerator + expected_date_numerator_sum_from threshold dates
          else expected_date_numerator_sum_from threshold dates

    theorem next_guarded_each_accumulator_spec (dates : List RubyDateValue) (acc threshold : Int) :
        #{date_guarded_each_helper} dates acc threshold =
          acc + expected_date_numerator_sum_from threshold dates := by
      induction dates generalizing acc with
      | nil => simp [#{date_guarded_each_helper}, expected_date_numerator_sum_from]
      | cons date dates ih =>
          simp only [#{date_guarded_each_helper}, expected_date_numerator_sum_from]
          by_cases h : threshold <= date.ajd_numerator
          · simp [h, ih, Int.add_assoc]
          · simp [h, ih]

    theorem sum_dates_from_matches_filtered_sum (dates : List RubyDateValue) (threshold : Int) :
        sum_dates_from dates threshold = expected_date_numerator_sum_from threshold dates := by
      simp [sum_dates_from, next_guarded_each_accumulator_spec]

    theorem date_stats_fold_spec (dates : List RubyDateValue) (count total : Int) :
        #{date_pair_each_helper} dates count total =
          (count + Int.ofNat dates.length, total + expected_date_numerator_sum dates) := by
      induction dates generalizing count total with
      | nil => simp [#{date_pair_each_helper}, expected_date_numerator_sum]
      | cons date dates ih =>
          simp only [#{date_pair_each_helper}, expected_date_numerator_sum, List.length_cons]
          rw [ih (count + 1) (total + date.ajd_numerator)]
          simp [Int.add_assoc]
          omega

    theorem date_stats_matches_sum_and_count (dates : List RubyDateValue) :
        date_stats dates = [expected_date_numerator_sum dates, Int.ofNat dates.length] := by
      simp [date_stats, date_stats_fold_spec]

    example : sum_dates_from [⟨10, 1⟩, ⟨30, 1⟩, ⟨20, 1⟩] 20 = 50 := by native_decide
    example : sum_dates_from [⟨10, 1⟩, ⟨30, 1⟩, ⟨20, 1⟩] 31 = 0 := by native_decide

    example : valid_on ⟨0, 2⟩ ⟨10, 2⟩ ⟨0, 1⟩ = true := by native_decide
    example : valid_on ⟨0, 2⟩ ⟨10, 2⟩ ⟨10, 2⟩ = false := by native_decide
    example : in_window ⟨5, 2⟩ ⟨0, 2⟩ ⟨10, 2⟩ = true := by native_decide
    example : in_window ⟨5, 2⟩ ⟨6, 2⟩ ⟨10, 2⟩ = false := by native_decide
  LEAN
  lean = File.join(dir, "DateWindowFeature.lean")
  File.write(lean, "#{generated}\n#{proofs}")
  compile_lean!(lean)
  load source
  cases = [
    [Date.new(2025, 1, 1), Date.new(2025, 2, 1), Date.new(2025, 1, 1)],
    [Date.new(2025, 1, 1), Date.new(2025, 2, 1), Date.new(2025, 2, 1)],
    [DateTime.new(2025, 1, 1, 0, 0, 0, "+09:00"), Date.new(2025, 2, 1), DateTime.new(2025, 1, 1, 0, 0, 0, "+09:00")],
    [Date.new(2025, 1, 1), DateTime.new(2025, 2, 1, 0, 0, 0, "+09:00"), DateTime.new(2025, 1, 31, 23, 30, 0, "+00:00")]
  ]
  # Every AJD denominator is positive for these valid Date/DateTime instances.
  lean_expr = ->(value) { "⟨#{value.ajd.numerator}, #{value.ajd.denominator}⟩" }
  eval_source = File.join(dir, "DateWindowFeatureEval.lean")
  eval_lines = cases.map do |lower, upper, point|
    "#eval IO.println (if valid_on #{lean_expr.call(lower)} #{lean_expr.call(upper)} #{lean_expr.call(point)} then \"DATE_RESULT=true\" else \"DATE_RESULT=false\")"
  end
  cases.each_with_index do |(lower, upper, point), index|
    eval_lines << "#eval IO.println (if in_window #{lean_expr.call(point)} #{lean_expr.call(lower)} #{lean_expr.call(upper)} then \"BETWEEN_RESULT_#{index}=true\" else \"BETWEEN_RESULT_#{index}=false\")"
  end
  sortable_dates = [Date.new(2025, 1, 3), nil, Date.new(2025, 1, 1), DateTime.new(2025, 1, 1, 0, 0, 0, "+00:00"), Date.new(2025, 1, 2)]
  lean_sort_input = sortable_dates.map { |date| date ? "some #{lean_expr.call(date)}" : "none" }.join(", ")
  eval_lines << "#eval IO.println s!\"SORT_RESULT={((sorted_dates [#{lean_sort_input}]).map (fun date => date.ajd_numerator))}\""
  lean_date_list = sortable_dates.compact.map { |date| lean_expr.call(date) }.join(", ")
  eval_lines << "#eval IO.println s!\"SUM_RESULT={sum_date_numerators [#{lean_date_list}]}\""
  eval_lines << "#eval IO.println s!\"NEXT_RESULT={sum_dates_from [#{lean_date_list}] #{sortable_dates.compact.first.ajd.numerator}}\""
  eval_lines << "#eval IO.println s!\"STATS_RESULT={date_stats [#{lean_date_list}]}\""
  cases.map(&:first).uniq.each_with_index do |date, index|
    ajd = date.ajd
    lean_date = "⟨#{ajd.numerator}, #{ajd.denominator}⟩"
    eval_lines << "#eval IO.println s!\"SHIFT_RESULT_#{index}={(shift #{lean_date} 3).ajd_numerator},{(retreat #{lean_date} 2).ajd_numerator},{(shift #{lean_date} (-2)).ajd_numerator},{(retreat #{lean_date} (-2)).ajd_numerator},{(tomorrow #{lean_date}).ajd_numerator},{(yesterday #{lean_date}).ajd_numerator}\""
  end
  File.write(eval_source, "#{generated}\nopen DateWindowFeature\n#{eval_lines.join("\n")}\n")
  lean_output, lean_error, lean_status = Open3.capture3(elan_env, "lake", "env", "lean", eval_source, chdir: ROOT)
  assert_true(lean_status.success?, "evaluate generated DateWindowFeature: #{lean_error}")
  lean_values = lean_output.scan(/DATE_RESULT=(true|false)/).flatten.map { |value| value == "true" }
  expected_lean = cases.map { |lower, upper, point| lower <= point && point < upper }
  assert_eq(expected_lean, lean_values, "Lean AJD comparisons match MRI Date/DateTime")
  between_values = lean_output.scan(/BETWEEN_RESULT_\d+=(true|false)/).flatten.map { |value| value == "true" }
  expected_between = cases.map { |lower, upper, point| point.between?(lower, upper) }
  assert_eq(expected_between, between_values, "Lean Date#between? matches MRI Date/DateTime")
  sorted_numerators = lean_output[/SORT_RESULT=\[([^\]]*)\]/, 1].to_s.split(", ").reject(&:empty?).map(&:to_i)
  expected_numerators = sortable_dates.compact.sort.map { |date| date.ajd.numerator }
  assert_eq(expected_numerators, sorted_numerators, "Lean compact/sort Date[] matches MRI")
  lean_sum = lean_output[/SUM_RESULT=(-?\d+)/, 1]&.to_i
  assert_eq(sortable_dates.compact.sum { |date| date.ajd.numerator }, lean_sum, "Lean stateful each fold matches MRI")
  lean_next_sum = lean_output[/NEXT_RESULT=(-?\d+)/, 1]&.to_i
  threshold = sortable_dates.compact.first.ajd.numerator
  expected_next_sum = sortable_dates.compact.sum { |date| date.ajd.numerator >= threshold ? date.ajd.numerator : 0 }
  assert_eq(expected_next_sum, lean_next_sum, "Lean each next guard matches MRI")
  lean_stats = lean_output[/STATS_RESULT=(\[[^\]]*\])/, 1]
  expected_stats = "[#{sortable_dates.compact.sum { |date| date.ajd.numerator }}, #{sortable_dates.compact.length}]"
  assert_eq(expected_stats, lean_stats, "Lean two-accumulator each fold matches sum/count")
  shifted_values = lean_output.scan(/SHIFT_RESULT_(\d+)=(-?\d+),(-?\d+),(-?\d+),(-?\d+),(-?\d+),(-?\d+)/)
    .sort_by { |row| Integer(row.first) }.map { |row| row.drop(1).map(&:to_i) }
  shift_dates = cases.map(&:first).uniq
  expected_shifted = shift_dates.map do |date|
    [date.ajd.numerator + 3 * date.ajd.denominator, date.ajd.numerator - 2 * date.ajd.denominator,
     date.ajd.numerator - 2 * date.ajd.denominator, date.ajd.numerator + 2 * date.ajd.denominator,
     date.tomorrow.ajd.numerator, date.yesterday.ajd.numerator]
  end
  assert_eq(expected_shifted, shifted_values, "Lean Date shifts match MRI Date/DateTime AJD")
  cases.each_with_index do |(lo, hi, date), index|
    ruby_value = DateWindowFeature.valid_on?(lo, hi, date)
    lean_value = lean_values[index]
    assert_eq(ruby_value, lean_value, "MRI/Lean Date/DateTime instant comparison")
    assert_eq(DateWindowFeature.in_window?(date, lo, hi), between_values[index], "MRI/Lean Date#between?")
  end
  shift_dates.each do |date|
    assert_eq(date.tomorrow, DateWindowFeature.tomorrow(date), "MRI Date#tomorrow")
    assert_eq(date.yesterday, DateWindowFeature.yesterday(date), "MRI Date#yesterday")
    assert_eq(date + 3, DateWindowFeature.shift(date, 3), "MRI Date#+ Integer")
    assert_eq(date - 2, DateWindowFeature.retreat(date, 2), "MRI Date#- Integer")
    assert_eq(date - 2, DateWindowFeature.shift(date, -2), "MRI Date#+ negative Integer")
    assert_eq(date + 2, DateWindowFeature.retreat(date, -2), "MRI Date#- negative Integer")
  end
  assert_eq(sortable_dates.compact.sort, DateWindowFeature.sorted_dates(sortable_dates), "MRI Array#compact.sort on Date/DateTime")
  assert_eq(sortable_dates.compact.sum { |date| date.ajd.numerator }, DateWindowFeature.sum_date_numerators(sortable_dates.compact), "MRI accumulated each result")
  assert_eq(expected_next_sum, DateWindowFeature.sum_dates_from(sortable_dates.compact, threshold), "MRI each next guard result")
  assert_eq([sortable_dates.compact.sum { |date| date.ajd.numerator }, sortable_dates.compact.length], DateWindowFeature.date_stats(sortable_dates.compact), "MRI two-accumulator each result")
  assert_true(true, "Date interval boundary cases and universal bound theorems compile")
end


puts "ALL RUBY -> LEAN IMPORT CHECKS PASSED (#{@assertions} assertions; the original Ruby and the generated Lean agreed on #{total_vectors} vectors, seed=#{SEED})."
