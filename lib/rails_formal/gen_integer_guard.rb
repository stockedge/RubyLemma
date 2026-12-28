# frozen_string_literal: true

require_relative 'gen_parametric_transaction'

module RailsFormal
  module GenIntegerGuard
    module_function

    LEMMAS = File.read(File.join(__dir__, 'integer_guard.lean'), encoding: 'UTF-8').freeze

    def generate(entry)
      ops = nil
      base = GenParametricTransaction.generate(
        entry.fetch('model'),
        entry.fetch('transaction_expressions'),
        entry.fetch('transaction_deltas')
      ) { |commands| ops = commands }
      return nil unless base

      model = entry.fetch('model')
      variables = model.fetch('db').keys.each_index.map { |i| "x#{i}" }
      current = variables.dup
      values = variables.dup
      delta_index = 0

      model.fetch('threads').first.each do |cmd|
        next unless cmd.first == 'db_add'

        delta = GenParametricTransaction.render(
          entry.fetch('transaction_deltas').fetch(delta_index),
          variables
        )
        delta_index += 1
        field_index = model.fetch('db').keys.index(cmd[1])
        values << delta
        values << "(#{current.fetch(field_index)} + (#{delta}))"
        current[field_index] = values.last
      end

      source = base + "\n" + LEMMAS + "\n"
      args = variables.join(' ')
      values_list = values.map { |value| "(#{value})" }.join(', ')
      input_list = variables.map { |value| "(#{value})" }.join(', ')
      source += <<~LEAN

        def safeInputs (#{args} : Int) : Bool :=
          ([#{values_list}] : List Int).all inInt64

        theorem safeInputsExact (#{args} : Int) :
            safeInputs #{args} = safeProgram [#{input_list}] [#{ops.join(', ')}] := by
          rfl
      LEAN

      source if source.bytesize <= 262_144
    rescue KeyError, TypeError, NoMethodError
      nil
    end

    def check(dir, entry)
      source = generate(entry)
      return { 'status' => 'unknown', 'reason' => 'unsupported_integer_guard' } unless source

      GenAudit.verify(dir, 'integer_guard.lean', source).merge(
        'scope' => 'symbolic_int64_guard',
        'variables' => entry.fetch('model').fetch('db').keys
      )
    end
  end
end
