# frozen_string_literal: true

require_relative "gen_trim_correspondence"

module RailsFormal
  class GenTrimExecution < GenTrimCorrespondence
    attr_reader :correspondence_shape

    def method_node
      @method
    end

    def return_arguments(inputs)
      return unless inputs.size == @params.size && @params.uniq.size == @params.size
      @return_bindings.map do |binding|
        return unless binding
        name, type = binding
        position = @params.index(name.to_sym)
        return unless position
        value = inputs[position]
        if block_given?
          return unless type == value
          next yield(position)
        end
        case type
        when :int then Integer === value ? "(#{value})" : (return)
        when :bool then [true, false].include?(value) ? value.to_s : (return)
        else return
        end
      end
    end

    def execution(site, units, trace, links, equations)
      base = correspondence(site, units, trace, links)
      return unless base

      catch(:unsupported) do
        @fuel = 1024
        rows = values(@call.arguments.arguments.first)
        ops, slots = program
        ids = site.fetch("candidates")
        hashes = ids.map { |id| units.fetch(id).fetch("sha256") }
        texts = ids.map { |id| @candidate_bytes.fetch(id).dup.force_encoding(Encoding::UTF_8) }
        outputs = texts.map { |text| text.codepoints.inspect }
        matches = rows.filter_map { |_, text, *| texts.index(text) }
        params = @inputs.values.map { |type, id| "(#{id} : #{type == :int ? 'Int' : 'Bool'})" }
        bodies = bodies_for(hashes, equations, params)
        # Lean parameters follow traversal order, including extra eval-local slots.
        bindings = params.first(@inputs.size).zip(@inputs.map { |name, (type, _)| [name, type] }).to_h
        hashes.each do |hash|
          equations.fetch(hash).first.each do |name, slot|
            param = "(#{slot} : Int)"
            binding = [name, :int]
            bindings[param] = bindings.fetch(param, binding) == binding ? binding : nil
          end
        end
        @return_bindings = params.uniq.map { |param| bindings[param] }
        call = "(TrimDecode.decode #{sequence[10].length} rawTrim).bind (fun ops => TrimVM.run #{ops.length} ops [#{slots.join(',')}] [])"
        model = GenEvalScope::MODEL.delete_prefix("import Std")
        reject if matches.empty?
        @correspondence_shape = [@inputs.size, matches.size]
        proof = execute_proof(params.uniq.join(" "), @inputs.values.map(&:last).join(" "), call, outputs, bodies, matches)
        result = [base, model, proof].join("\n")
        result if result.bytesize <= 1_048_576
      end
    end

    private

    def bodies_for(hashes, equations, params)

      hashes.map do |hash|
        equation = equations[hash]
        reject unless equation

        vars, run, expected = equation
        rename = {}

        vars.each do |name, slot|
          reject unless @params.include?(name.to_sym)

          earlier_names = @method.body.body[0...-1].map(&:name)
          reject if earlier_names.include?(name.to_sym)

          if (input = @inputs[name])
            reject unless input.first == :int
            rename[slot] = input.last
          else
            params << "(#{slot} : Int)"
          end
        end

        [run, expected].map do |term|
          term.gsub(/\bx\d+_\d+\b/) { |slot| rename.fetch(slot, slot) }
        end
      end
    end

    def execute_proof(params, args, call, outputs, bodies, matches)
      clauses = outputs.each_index.map do |idx|
        "(And (selected = some #{outputs[idx]}) (result = #{bodies[idx][1]}))"
      end
      dispatch = outputs.each_index.map { |idx| "if selected = some #{outputs[idx]} then #{bodies[idx][0]} else " }.join + "none"

      lines = [
        "def trimOutcome #{params} (selected : Option (List Nat)) : Prop :=",
        "  let result := #{dispatch}",
        "  #{fold('Or', clauses)}"
      ]
      values = params.scan(/\((\w+) :/).flatten.join(" ")
      lines << "theorem trimExecuted #{params} : trimOutcome #{values} (#{call}) := by"
      lines << "  have hc := trimCorrespondence #{args}"

      pattern = matches.map { "h" }.reduce { |a, b| "(#{a} | #{b})" }
      lines << (matches.one? ? "  rcases hc with h" : "  rcases hc with #{pattern}")

      matches.each do |i|
        tactics = ["rw [h.2.2]", "unfold trimOutcome"] + ["left"] * (outputs.length - i - 1)
        tactics << "right" if i.positive?
        tactics << "exact And.intro rfl rfl"
        lines << "  · " + tactics.join("\n    ")
      end

      lines << "def trimReturn #{params} : Option Int := let selected := #{call}; let result := #{dispatch}; result.map Prod.fst"
      lines << "theorem trimReturnsInteger #{params} : ∃ value, trimReturn #{values} = some value := by"
      lines << "  have h := trimExecuted #{values}"
      lines << "  simp only [trimOutcome] at h"
      lines << "  simp only [trimReturn]"
      pattern = outputs.each_index.map { "h" }.reduce { |a, b| "(#{a} | #{b})" }
      lines << (outputs.one? ? "  rcases h with h" : "  rcases h with #{pattern}")
      outputs.each_index do
        tactics = ["rw [h.2]"]
        tactics << "exact ⟨_, rfl⟩"
        lines << "  · " + tactics.join("\n    ")
      end

      lines.join("\n")
    end
  end
end
