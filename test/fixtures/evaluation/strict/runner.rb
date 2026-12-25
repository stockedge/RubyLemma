# frozen_string_literal: true

require "coverage"
require "json"

source, module_name, method_name, vectors_path, seed = ARGV
raise ArgumentError, "usage: runner.rb SOURCE MODULE METHOD VECTORS SEED" if [source, module_name, method_name, vectors_path, seed].any? { |value| value.to_s.empty? }

absolute_source = File.expand_path(source)
Coverage.start(lines: true)
require absolute_source

vectors = JSON.parse(File.read(vectors_path, encoding: "utf-8")).fetch("vectors")
mod = Object.const_get(module_name)
results = vectors.map do |vector|
  begin
    actual = mod.public_send(method_name, *vector.fetch("args"))
    { "id" => vector.fetch("id"), "expected" => vector["expected"], "actual" => actual, "passed" => actual == vector["expected"] }
  rescue StandardError => error
    { "id" => vector.fetch("id"), "expected" => vector["expected"], "actual" => nil, "error" => "#{error.class}: #{error.message}", "passed" => false }
  end
end
coverage = Coverage.result[absolute_source]
coverage = coverage[:lines] || coverage["lines"] if coverage.is_a?(Hash)
covered = Array(coverage).count { |hits| hits && hits.positive? }
executable = Array(coverage).count { |hits| !hits.nil? }
puts JSON.generate({
  "seed" => Integer(seed),
  "results" => results,
  "failures" => results.reject { |row| row.fetch("passed") },
  "coverage" => executable.zero? ? nil : (covered.to_f / executable).round(4)
})
