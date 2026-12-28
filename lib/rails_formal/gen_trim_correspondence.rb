# frozen_string_literal: true

require_relative "gen_trim_bytecode"
require_relative "gen_trim_decode"

module RailsFormal
  class GenTrimCorrespondence < GenTrimBytecode
    def correspondence(site, units, trace, links)
      code = build(site, units, trace, links)
      raw = code && GenTrimDecode.certificate(sequence, code)
      return unless raw

      catch(:unsupported) do
        @fuel = 1024
        rows = values(@call.arguments.arguments.first)
        ops, slots = program
        groups = site.fetch("candidate_guards")
        outputs = site.fetch("candidates").map { |id| @candidate_bytes.fetch(id) }

        guards = groups.map do |group|
          fold("Or", group.map do |guard|
            fold("And", guard.map do |key, value|
              name, bound = key.split(" < ", 2)
              reject unless [true, false].include?(value) && (!bound || /\A-?\d{1,310}\z/.match?(bound))
              tree = GenGuardProjection.tree(name)
              reject unless tree && (bound || String === tree)
              translated = GenGuardProjection.lean(tree) do |input|
                var = @inputs.fetch(input) { reject }
                reject unless var.first == (bound ? :int : :bool)
                var.last
              end
              term = bound ? "(#{translated} < (#{bound} : Int))" : "(#{translated} = true)"
              value ? term : "(Not #{term})"
            end)
          end)
        end

        params = @inputs.values.map do |type, id|
          "(#{id} : #{type == :int ? 'Int' : 'Bool'})"
        end.join(" ")

        clauses = []
        indices = []
        rows.each_with_index do |(_path, text, lean_expression, _), index|
          match = outputs.index(text.b)
          next if match.nil?

          selected = fold("And", guards.each_with_index.map { |g, j| j == match ? g : "(Not #{g})" })
          indices << index
          clauses << "(And #{selected} (And (#{lean_expression} = (#{text.codepoints.inspect} : List Nat)) ((TrimDecode.decode #{sequence[10].length} rawTrim).bind (fun ops => TrimVM.run #{ops.length} ops [#{slots.join(',')}] []) = some (#{text.codepoints.inspect} : List Nat))))"
        end
        reject if indices.empty?
        proof = joint(params, @inputs.values.map(&:last).join(" "), clauses, indices)
        result = raw + "\n\n" + proof + "\n"
        result if result.bytesize <= 1_048_576
      end
    rescue StandardError
      nil
    end

    private

    def joint(params, args, clauses, indices)
      lines = ["theorem trimCorrespondence #{params} : #{fold('Or', clauses)} := by"]
      pattern = indices.map { "h" }.reduce { |a, b| "(#{a} | #{b})" }
      lines << (indices.one? ? "  have h := pathsCover #{args}" : "  rcases pathsCover #{args} with #{pattern}")

      indices.each_with_index do |idx, i|
        tactics = ["left"] * (indices.length - i - 1)
        tactics << "right" if i.positive?
        tactics += [
          "have hp := trimPath#{idx} #{args} h",
          "refine ⟨hp.1, hp.2, ?_⟩",
          "rw [trimDecodeExact]",
          "exact trimBytecode#{idx} #{args} h"
        ]
        lines << (indices.one? ? "  " : "  · ") + tactics.join(indices.one? ? "\n  " : "\n    ")
      end

      lines.join("\n")
    end
  end
end
