# frozen_string_literal: true

require_relative "gen_guard_source"
require_relative "gen_substitution"

module RailsFormal
  class GenSubstitutionPaths < GenGuardSource
    def build(site, units, trace)
      catch(:unsupported) do
        base = GenSubstitution.certificate(trace, site, units)
        reject unless base

        reject unless @method.body
        reject unless @method.body.body.last.equal?(@call)
        reject unless @call.receiver.nil?
        reject unless @call.name == :eval
        reject unless @call.arguments&.arguments&.one?
        reject if @call.block
        reject unless Prism::CallNode === (substitution = @call.arguments.arguments.first)
        reject unless [:sub, :gsub].include?(substitution.name)
        reject if substitution.block || substitution.safe_navigation?
        reject unless substitution.arguments&.arguments&.length == 2
        pattern_node, replacement_node = substitution.arguments.arguments
        @inputs = {}
        @params = @method.parameters.requireds.map(&:name)
        @locals = {}
        @fuel = 1024

        @method.body.body[0...-1].each do |stmt|
          reject unless Prism::LocalVariableWriteNode === stmt && stmt.depth.zero?
          bind(stmt.name, values(stmt.value))
        end

        texts = values(substitution.receiver)
        patterns = values(pattern_node)
        replacements = values(replacement_node)
        reject unless (texts.length * patterns.length * replacements.length).between?(1, 32)

        rows = texts.product(patterns, replacements).map do |(p, text, _), (q, pattern, _), (r, replacement, _)|
          reject unless text.is_a?(String) && pattern.is_a?(String) && replacement.is_a?(String)
          reject if pattern.empty?
          [fold("And", [p, q, r]), text, pattern, replacement]
        end
        ids = site.fetch("candidates")
        groups = site.fetch("candidate_guards")
        reject if site["truncated"] || ids.empty? || ids.size != groups.size
        reject unless ids.uniq.size == ids.size

        hashes = ids.map { |i| units.fetch(i).fetch("sha256") }
        reject unless hashes.uniq.size == hashes.size
        outputs = ids.map { |i| @candidate_bytes.fetch(i) }
        reject unless outputs.map { |v| Digest::SHA256.hexdigest(v) } == hashes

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
        cases = @inputs.values.filter_map { |type, id| "cases #{id} <;> " if type == :bool }
        reject if cases.size > 5 || rows.empty?

        paths = []
        proofs = rows.each_with_index.map do |(path, text, pattern, replacement), index|
          trace_index = trace.index { |row| row.take(4) == [substitution.name, text, pattern, replacement] }
          unless trace_index
            next "theorem substitutionImpossible#{index} #{params} : Not #{path} := by\n  #{cases.join}simp <;> omega"
          end
          output = trace.fetch(trace_index).fetch(4)
          matches = ids.each_index.select { |candidate_index| outputs[candidate_index] == output }
          reject unless matches.one?
          candidate_index = matches.first
          candidate_bytes = output.bytes.inspect

          conditions = guards.each_with_index.map do |guard, guard_index|
            guard_index == candidate_index ? guard : "(Not #{guard})"
          end
          condition = fold("And", conditions)
          paths << path

          "theorem substitutionPath#{index} #{params} : #{path} → (#{condition} ∧ replaceBytes #{substitution.name == :gsub ? 'true' : 'false'} #{pattern.bytes.inspect} #{replacement.bytes.inspect} #{text.bytesize} #{text.bytes.inspect} = #{candidate_bytes}) := by\n  intro h\n  constructor\n  · #{cases.join}simp_all <;> omega\n  · exact substitution#{trace_index}"
        end

        coverage = fold("Or", paths)
        cover = "theorem pathsCover #{params} : #{coverage} := by\n  #{cases.join}simp <;> omega\n"
        <<~LEAN
          #{base}

          #{proofs.join("\n\n")}

          #{cover}
        LEAN
      end
    rescue StandardError
      nil
    end
  end
end
