# frozen_string_literal: true

require_relative "gen_transaction_polynomial"

require_relative "gen_transaction_invariants"

module RailsFormal
  module GenTransactionProof
    module_function

    def conservation(declarations, vectors, fields, variable_list, binder_list)
      results = vectors.each_with_index.map do |vector, vector_index|
        indices = vector.each_index.reject { |i| vector[i].zero? }
        weights = indices.map { |i| [fields[i], vector[i]] }.to_h
        left = indices.map do |i|
          "(#{vector[i]}) * result#{i} #{variable_list}"
        end
        right = indices.map do |i|
          "(#{vector[i]}) * x#{i}"
        end

        declarations << "theorem conserved#{vector_index} (#{binder_list}) : #{left.join(' + ')} = #{right.join(' + ')} := by"
        declarations << "  rw [#{indices.map { |index| "formula#{index}" }.join(', ')}] <;> grind"
        declarations << ""
        { "theorem" => "conserved#{vector_index}", "weights" => weights }
      end

      results
    end

    def generate(model, trees)
      catch(:unsupported) do
        initial = model.fetch("db")
        expected = model.fetch("final").fetch("db")

        unless initial.is_a?(Hash) && expected.is_a?(Hash) && trees.is_a?(Hash)
          throw :unsupported
        end

        fields = initial.keys
        throw :unsupported if fields.empty? || fields.length > 12
        throw :unsupported unless trees.keys == fields
        throw :unsupported unless expected.keys.all? { |field| fields.include?(field) }
        throw :unsupported unless initial.values.all? { |value| value.is_a?(Integer) }
        throw :unsupported unless expected.values.all? { |value| value.is_a?(Integer) }

        variables = fields.each_index.map { |index| "x#{index}" }
        variable_list = variables.join(" ")
        binder_list = "#{variable_list} : Int"

        render_tree = lambda do |tree|
          unless tree.is_a?(Array) && tree[0].is_a?(String)
            throw :unsupported
          end

          case tree[0]
          when "var"
            throw :unsupported unless tree.length == 2 && tree[1].is_a?(Integer)
            index = tree[1]
            throw :unsupported unless index >= 0 && index < fields.length
            variables.fetch(index)
          when "lit"
            throw :unsupported unless tree.length == 2 && tree[1].is_a?(Integer)
            "(#{tree[1]})"
          when "+", "-", "*"
            throw :unsupported unless tree.length == 3
            left = render_tree.call(tree[1])
            right = render_tree.call(tree[2])
            "(#{left} #{tree[0]} #{right})"
          else
            throw :unsupported
          end
        end

        formulas = {}
        declarations = ["import Std", ""]

        fields.each_with_index do |field, index|
          raw_expression = render_tree.call(trees.fetch(field))
          polynomial = GenTransactionPolynomial.render(
            GenTransactionPolynomial.normalize(trees.fetch(field))
          )
          throw :unsupported unless polynomial.is_a?(String)

          declarations << "def result#{index} (#{binder_list}) : Int := #{raw_expression}"
          declarations << ""
          declarations << "theorem formula#{index} (#{binder_list}) : result#{index} #{variable_list} = #{polynomial} := by"
          declarations << "  unfold result#{index}"
          declarations << "  grind"
          declarations << ""

          formulas[field] = polynomial
        end

        expected.each do |field, value|
          index = fields.index(field)
          args = initial.values.map { |n| "(#{n})" }.join(" ")
          declarations << "theorem example#{index} : result#{index} #{args} = (#{value}) := by"
          declarations << "  rw [formula#{index}] <;> decide"
          declarations << ""
        end

        vectors = catch(:unsupported) { GenTransactionInvariants.basis(trees) }
        laws = vectors && conservation(declarations, vectors, fields, variable_list, binder_list)
        [declarations.join("\n"), formulas, laws]
      end
    rescue KeyError, NoMethodError, TypeError
      nil
    end
  end
end
