# frozen_string_literal: true

require_relative "gen_trim_execution"

module RailsFormal
  class GenTrimPrefix < GenTrimExecution
    def prefix_execution(site, units, trace, links, equations)
      original = @method
      prefix = original.body.body[0...-1].map { |node| local_write(node) }
      return unless prefix.any? && prefix.all? { |node| node.is_a?(Prism::LocalVariableWriteNode) }

      @method = original.copy(body: original.body.copy(body: prefix + [original.body.body.last]))
      @rhs = prefix.map(&:value)
      @updated = {}
      proof = execution(site, units, trace, links, equations)
      return unless proof

      catch(:unsupported) do
        result = state_proof(proof)
        result if result.bytesize <= 1_048_576
      end
    ensure
      @method = original
    end

    private

    # Expand only local arithmetic updates. Replay still uses the original ISeq.
    def local_write(node)
      return node unless node.is_a?(Prism::LocalVariableOperatorWriteNode)
      return node unless node.depth.zero? && %i[+ - *].include?(node.binary_operator)

      Prism::DesugarCompiler.new.visit(node)
    end

    def state_proof(proof)
      ops, slots = program
      reject unless ops

      after = slots.dup
      @updated.each do |name, term|
        i = sequence[10].index(name)
        reject unless i
        after[sequence[10].length + 2 - i] = ".num (#{term})"
      end

      params = @inputs.values.map do |type, id|
        "(#{id} : #{type == :int ? 'Int' : 'Bool'})"
      end.join(" ")

      prefix = File.read(File.join(__dir__, "trim_prefix.lean"), encoding: "UTF-8")
      args = @inputs.values.map(&:last).join(" ")
      state = <<~LEAN
        #{prefix}
        def trimPrefixLocals #{params} : Option (List TrimVM.V) :=
          (TrimDecode.decode #{sequence[10].length} rawTrim).bind (fun ops => TrimVM.prefixLocals ops [#{slots.join(",")}] [])
        theorem trimPrefixState #{params} : trimPrefixLocals #{args} = some [#{after.join(",")}] := by rfl
      LEAN
      proof.insert(proof.index("def trimOutcome "), state)
    end

    def values(node)
      return number(node) if @rhs.any? { |rhs| rhs.equal?(node) }

      super
    end

    def bind(name, term)
      reject unless term.is_a?(String) && term.bytesize <= 8192

      @updated[name] = term
    end

    def number(node)
      if node.is_a?(Prism::LocalVariableReadNode) && node.depth.zero? && @updated.key?(node.name)
        return @updated.fetch(node.name)
      end

      super
    end

    def bodies_for(hashes, equations, params)
      hashes.map do |hash|
        equation = equations[hash]
        reject unless equation

        vars, run, expected = equation
        rename = {}
        projected = {}

        vars.each do |name, slot|
          reject unless @updated.key?(name.to_sym) || @params.include?(name.to_sym)

          if @updated.key?(name.to_sym)
            rename[slot] = @updated.fetch(name.to_sym)
          elsif (input = @inputs[name])
            reject unless input.first == :int
            rename[slot] = input.last
          else
            params << "(#{slot} : Int)"
          end
        end

        args = @inputs.values.map(&:last).join(" ")
        vars.each do |name, slot|
          next unless @updated.key?(name.to_sym)
          i = sequence[10].index(name.to_sym)
          reject unless i
          k = sequence[10].length + 2 - i
          projected[slot] = "(TrimVM.prefixValue (trimPrefixLocals #{args}) #{k})"
        end

        run = run.gsub(/\bsome (x\d+_\d+)\b/) do |original|
          projected.fetch($1, original)
        end
        reject if run.scan(/\bx\d+_\d+\b/).any? { |slot| projected.key?(slot) }

        [run, expected].map do |term|
          reject unless term.is_a?(String) && term.bytesize <= 8192

          term.gsub(/\bx\d+_\d+\b/) { |slot| rename.fetch(slot, slot) }
        end
      end
    end
  end
end
