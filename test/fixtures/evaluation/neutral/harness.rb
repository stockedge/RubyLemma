# frozen_string_literal: true

require "coverage"
require "json"

# Executes checked-in or generated vectors against one neutral fixture and
# reports value mismatches, line coverage, and method-surface extraction
# accuracy. It deliberately does not decide whether a run "passes"; the caller
# owns the reference values and the evaluation policy.
fixture_path, module_name, method_name, vectors_path, normalize = ARGV
raise ArgumentError, "usage: harness.rb FIXTURE MODULE METHOD VECTORS_JSON [resolution]" if [fixture_path, module_name, method_name, vectors_path].any? { |value| value.to_s.empty? }

absolute_fixture = File.expand_path(fixture_path)
Coverage.start(lines: true)
require absolute_fixture

vectors = JSON.parse(File.read(vectors_path, encoding: "utf-8")).fetch("vectors")
mod = Object.const_get(module_name)

def method_parameters(mod, method_name)
  if mod.respond_to?(method_name)
    mod.method(method_name).parameters
  else
    mod.instance_method(method_name).parameters
  end
end

def call_method(mod, method_name, args)
  parameters = method_parameters(mod, method_name)
  keywords = parameters.select { |kind, _name| %i[keyreq key].include?(kind) }.map(&:last)
  if keywords.length == args.length && parameters.none? { |kind, _name| %i[req opt rest].include?(kind) }
    mod.public_send(method_name, **keywords.zip(args).to_h)
  else
    mod.public_send(method_name, *args)
  end
end

def normalize_value(value, normalize, method_name)
  return value unless normalize == "resolution" || value.class.name.end_with?("Resolution")

  [value.status.to_s, value.value, value.version]
end

def decode_arg(value)
  if value.is_a?(String) && value.start_with?(":") && value.length > 1
    value[1..].to_sym
  elsif value.is_a?(Array)
    value.map { |item| decode_arg(item) }
  else
    value
  end
end

results = vectors.map do |vector|
  args = decode_arg(vector.fetch("args"))
  if normalize == "resolution" && args.length == 3 && args[0].is_a?(Array) && args[1].is_a?(Array)
    args = [{ version: args[0][0], value: args[0][1] }, { version: args[1][0], value: args[1][1] }, args[2]]
  end
  begin
    actual = normalize_value(call_method(mod, method_name, args), normalize, method_name)
    { "id" => vector.fetch("id"), "args" => args, "expected" => vector["expected"], "actual" => actual,
      "passed" => actual == vector["expected"] }
  rescue StandardError => error
    { "id" => vector.fetch("id"), "args" => args, "expected" => vector["expected"], "actual" => nil,
      "error" => "#{error.class}: #{error.message}", "passed" => false }
  end
end

coverage_hash = Coverage.result
coverage_lines = coverage_hash[absolute_fixture] ||
                 coverage_hash.find { |path, _| File.expand_path(path) == absolute_fixture }&.last ||
                 coverage_hash.find { |path, _| File.basename(path) == File.basename(absolute_fixture) }&.last
coverage_lines = coverage_lines[:lines] || coverage_lines["lines"] if coverage_lines.is_a?(Hash)
coverage = if coverage_lines
  executable = coverage_lines.count { |hits| !hits.nil? }
  covered = coverage_lines.count { |hits| hits && hits.positive? }
  executable.zero? ? nil : (covered.to_f / executable).round(4)
end

def static_method_surface(path)
  require "prism"
  methods = []
  walk = lambda do |node|
    if node.is_a?(Prism::DefNode)
      params = node.parameters
      names = []
      names.concat(params.requireds.map { |item| item.name.to_s }) if params
      names.concat(params.optionals.map { |item| item.name.to_s }) if params
      names.concat(params.keywords.map { |item| item.name.to_s }) if params
      names << "*#{params.rest.name}" if params&.rest
      names << "**#{params.keyword_rest.name}" if params&.keyword_rest
      methods << [node.name.to_s, names.sort]
    end
    node.compact_child_nodes.each { |child| walk.call(child) }
  end
  walk.call(Prism.parse_file(path).value)
  methods.uniq
rescue LoadError, StandardError
  nil
end

def runtime_method_surface(mod, method_name)
  parameters = method_parameters(mod, method_name)
  names = parameters.map do |kind, name|
    case kind
    when :req, :opt, :keyreq, :key then name.to_s
    when :rest then "*#{name}"
    when :keyrest then "**#{name}"
    else name.to_s
    end
  end
  [[method_name, names.sort]]
end

static = static_method_surface(absolute_fixture)
static = static.select { |name, _params| name == method_name } if static
runtime = runtime_method_surface(mod, method_name)
extraction_accuracy = if static.nil?
  nil
else
  matched = (static & runtime).length
  total = (static | runtime).length
  total.zero? ? nil : (matched.to_f / total).round(4)
end

puts JSON.generate({
  "fixture" => fixture_path,
  "module" => module_name,
  "method" => method_name,
  "vectors" => results.length,
  "failures" => results.reject { |result| result.fetch("passed") },
  "passed" => results.all? { |result| result.fetch("passed") },
  "coverage" => coverage,
  "extraction_accuracy" => extraction_accuracy,
  "results" => results
})
