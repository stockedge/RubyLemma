# frozen_string_literal: true

require_relative 'gen_integer_guard'
require_relative 'gen_parametric_transaction'

module RailsFormal
  module GenGuardedLaws
    module_function

    def check(dir, entry, joint)
      candidates = joint['candidates']
      return { 'status' => 'unknown' } unless joint['status'] == 'proved' &&
                                             candidates.is_a?(Array) &&
                                             (1..6).cover?(candidates.length)

      base = GenIntegerGuard.generate(entry)

      ops = nil
      proof = GenParametricTransaction.generate(
        entry.fetch('model'),
        entry.fetch('transaction_expressions'),
        entry.fetch('transaction_deltas')
      ) { |commands| ops = commands }

      return { 'status' => 'unknown' } unless base && proof && ops

      model = entry.fetch('model')
      db_size = model.fetch('db').size
      candidates = candidates.map do |candidate|
        weights = candidate.fetch('weights')
        change = candidate.fetch('change')

        raise ArgumentError unless weights.is_a?(Array) &&
                                   weights.length == db_size &&
                                   weights.all? { |weight| weight.is_a?(Integer) } &&
                                   change.is_a?(Integer) && change.abs <= 10**12 &&
                                   weights.any?(&:nonzero?)

        weights.each do |weight|
          raise ArgumentError unless weight.abs <= 10_000
        end

        { 'weights' => weights, 'change' => change }
      end

      variables = model.fetch('db').keys.each_index.map { |index| "x#{index}" }
      result_values = variables.each_index.map do |index|
        "result#{index} #{variables.join(' ')}"
      end
      sum = lambda do |weights, values|
        weights.each_with_index.map { |weight, index| "(#{weight}) * (#{values.fetch(index)})" }.join(' + ')
      end
      db = variables.each_index.map { |index| "t.1[#{index}]?.getD 0" }
      lhs = candidates.map { |candidate| sum.call(candidate.fetch('weights'), db) }.join(', ')
      rhs = candidates.map do |candidate|
        "(#{sum.call(candidate.fetch('weights'), variables)}) + (#{candidate.fetch('change')})"
      end.join(', ')
      explicit = candidates.map { |candidate| sum.call(candidate.fetch('weights'), result_values) }.join(', ')
      projection = "(((run { (initial [[#{ops.join(',')}]] 0 []) with db := [#{variables.join(',')}] } [#{ops.map { |op| "(0,#{op})" }.join(',')}]).map (fun s => (s.db, s.owner, s.pending, s.saves, s.todo))).map (fun t => [#{lhs}]))"
      initial_values = model.fetch('db').values.map { |value| "(#{value})" }.join(' ')

      theorem = <<~LEAN

        theorem runLaws (#{variables.join(' ')} : Int) : #{projection} = some [#{rhs}] := by
          rw [allInitialStates]
          change some ([#{explicit}] : List Int) = some [#{rhs}]
          rw [#{variables.each_index.map { |index| "formula#{index}" }.join(', ')}] <;> grind

        theorem guardedRunLaws (#{variables.join(' ')} : Int) :
          (if safeProgram [#{variables.join(', ')}] [#{ops.join(', ')}]
            then #{projection}
            else none) =
          (if safeInputs #{variables.join(' ')} then some [#{rhs}] else none) := by
            rw [safeInputsExact, runLaws]

        theorem exampleInDomain : safeInputs #{initial_values} = true := by
          decide
      LEAN

      GenAudit.verify(dir, 'guarded_laws.lean', base + theorem).merge(
        'scope' => 'guarded_int64_program',
        'candidates' => candidates
      )
    rescue ArgumentError, KeyError, TypeError, NoMethodError
      { 'status' => 'unknown' }
    end
  end
end
