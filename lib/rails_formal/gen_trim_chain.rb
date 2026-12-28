# frozen_string_literal: true
require_relative "gen_trim"

module RailsFormal
  module GenTrimChain
    module_function

    def certificate(rows, links, site, units)
      return unless rows.is_a?(Array) && rows.length <= 128
      return unless links.is_a?(Array) && links.length == rows.length
      return unless site.is_a?(Hash) && units.respond_to?(:fetch)
      return unless site["candidates"].is_a?(Array)

      base = GenTrim.certificate(rows, site, units)
      return unless base

      ops = %i[strip lstrip rstrip chop chomp delete_prefix delete_suffix]
      producers = {}.compare_by_identity
      rows.each_with_index do |row, index|
        return unless row.is_a?(Array) && row.length == 5
        return unless links[index].is_a?(Array) && links[index].length == 2
        return unless links[index][1] == row && links[index][0].eql?(producers[row[1]])
        producers[row[3]] = index
      end

      terminal_indices = rows.each_index.select { |index| rows[index][4] }
      return if terminal_indices.empty?

      theorems = terminal_indices.each_with_index.map do |terminal_index, theorem_index|
        chain = []
        current = terminal_index
        seen = {}

        loop do
          return unless current.is_a?(Integer) && current >= 0 && current < rows.length
          return if seen[current]

          seen[current] = true
          chain << current
          parent = links[current][0]
          break if parent.nil?
          return unless parent.is_a?(Integer) && parent >= 0 && parent < current && !rows[parent][4]

          current = parent
        end

        chain.reverse!
        tuples = chain.map do |index|
          op, input, arg, output, = rows[index]
          return unless ops.include?(op)
          return unless [input, arg, output].all? { |value| value.is_a?(String) }

          "(#{ops.index(op)}, #{arg.codepoints.inspect}, #{input.codepoints.inspect}, #{output.codepoints.inspect})"
        end

        root_input = rows[chain.first][1].codepoints.inspect
        terminal_output = rows[terminal_index][3].codepoints.inspect
        "theorem trimChain#{theorem_index} : EvalTrim.replay #{root_input} [#{tuples.join(", ")}] = some #{terminal_output} := by decide"
      end

      source = base + File.read(File.join(__dir__, "trim_chain.lean"), encoding: "UTF-8") +
        "\n" + theorems.join("\n") + "\n"
      return if source.bytesize > 262_144

      source
    rescue KeyError, IndexError, TypeError, NoMethodError, SystemCallError
      nil
    end
  end
end
