# frozen_string_literal: true

require "prism"

source_path, output_path = ARGV
abort "usage: project_abstract_word_count.rb EVENT_RB OUTPUT_RB" unless output_path
source = File.read(source_path)
parse = Prism.parse(source)
abort "Event source has Prism parse errors" unless parse.success?

visitor = Class.new(Prism::Visitor) do
  attr_reader :method_node

  def visit_def_node(node)
    @method_node = node if node.name == :abstract_word_count
    super
  end
end.new
parse.value.accept(visitor)
node = visitor.method_node
abort "Event#abstract_word_count was not found" unless node&.body
abort "method unexpectedly takes parameters" unless node.parameters.nil?

body = node.body.location.slice
unless body.strip == "abstract.to_s.split.size" && body.scan("abstract.to_s").length == 1
  abort "unsupported abstract_word_count body; refusing to project a changed method"
end

projected_body = body.sub("abstract.to_s", "abstract_text.to_s")
File.write(output_path, "def abstract_word_count(abstract_text)\n  #{projected_body.strip}\nend\n")
