# frozen_string_literal: true
require "digest"

module RailsFormal
  module GenTrim
    module_function

    MODEL = File.read(File.join(__dir__, "eval_trim.lean"), encoding: "UTF-8").freeze

    def certificate(rows, site, units)
      return unless rows.is_a?(Array) && rows.length <= 128
      return unless site.is_a?(Hash) && units.respond_to?(:fetch)
      return unless site["candidates"].is_a?(Array)

      ops = %i[strip lstrip rstrip chop chomp delete_prefix delete_suffix]
      rows.each do |row|
        return unless row.is_a?(Array) && row.length == 5

        op, input, arg, output, terminal = row
        return unless ops.include?(op)
        return unless [input, arg, output].all? do |value|
          value.is_a?(String) &&
            (value.encoding == Encoding::UTF_8 || value.encoding == Encoding::US_ASCII) &&
            value.valid_encoding? &&
            value.bytesize <= 512
        end
        return unless terminal == true || terminal == false
        return if %i[strip lstrip rstrip chop].include?(op) && !arg.empty?
      end

      return if rows.empty? || site["truncated"]
      terminal_rows = rows.select { |row| row[4] }
      return if terminal_rows.empty?

      expected = site["candidates"].map do |index|
        return unless Integer === index && index >= 0

        return unless units.fetch(index)["origin"] == "candidate"
        units.fetch(index).fetch("sha256")
      end

      outputs = terminal_rows.map { |row| Digest::SHA256.hexdigest(row[3]) }.uniq
      return unless outputs == expected

      return if rows.sum { |row| row.take(4).grep(String).sum(&:bytesize) } > 16_384

      lines = rows.each_with_index.map do |(op, input, arg, output, _terminal), index|
        op_index = ops.index(op)
        input_points = input.codepoints.inspect
        arg_points = arg.codepoints.inspect
        output_points = output.codepoints.inspect
        "theorem trimStep#{index} : EvalTrim.applyTrim #{op_index} #{input_points} #{arg_points} = #{output_points} := by decide"
      end

      MODEL + "\n" + lines.join("\n") + "\n"
    rescue KeyError, IndexError, TypeError, NoMethodError
      nil
    end
  end
end
