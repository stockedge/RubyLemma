# frozen_string_literal: true

require_relative 'gen_parametric_transaction'

module RailsFormal
  module GenTransactionRunLaws
    module_function

    def check(dir, entry, proposals)
      rows = proposals.fetch('results', []).select { |row| row['status'] == 'proved' }
      return { 'status' => 'unknown', 'reason' => 'no_proved_candidates' } if rows.empty?

      ops = nil
      proof = GenParametricTransaction.generate(
        entry.fetch('model'),
        entry.fetch('transaction_expressions'),
        entry.fetch('transaction_deltas')
      ) { |commands| ops = commands }

      return { 'status' => 'unknown', 'reason' => 'unsupported_parametric_transaction' } unless proof && ops

      model = entry.fetch('model')
      db_size = model.fetch('db').size
      raise ArgumentError if rows.size > 6
      candidates = rows.map do |row|
        row = row.fetch('candidate')
        weights = row.fetch('weights')
        change = row.fetch('change')

        raise ArgumentError unless weights.is_a?(Array) &&
                                   weights.length == db_size &&
                                   weights.all? { |weight| weight.is_a?(Integer) } &&
                                   change.is_a?(Integer) && change.abs <= 10**12 &&
                                   weights.any?(&:nonzero?)

        weights.each_with_index do |weight, index|
          raise ArgumentError unless weight.abs <= 10_000
          raise ArgumentError unless index < db_size
        end

        { 'weights' => weights, 'change' => change }
      end

      variables = model.fetch('db').keys.each_index.map { |index| "x#{index}" }
      result_values = variables.each_index.map do |index|
        "result#{index} #{variables.join(' ')}"
      end
      sum = ->(weights, values) { weights.each_with_index.map { |w,i| "(#{w}) * (#{values.fetch(i)})" }.join(" + ") }
      db = variables.each_index.map { |i| "t.1[#{i}]?.getD 0" }
      lhs = candidates.map { |c| sum.call(c.fetch('weights'), db) }.join(', ')
      rhs = candidates.map { |c| "(#{sum.call(c.fetch('weights'), variables)}) + (#{c.fetch('change')})" }.join(', ')
      explicit = candidates.map { |c| sum.call(c.fetch('weights'), result_values) }.join(', ')
      theorem = <<~LEAN

        theorem runLaws (#{variables.join(' ')} : Int) : (((run { (initial [[#{ops.join(',')}]] 0 []) with db := [#{variables.join(',')}] } [#{ops.map { |op| "(0,#{op})" }.join(',')}]).map (fun s => (s.db, s.owner, s.pending, s.saves, s.todo))).map (fun t => [#{lhs}])) = some [#{rhs}] := by
          rw [allInitialStates]
          change some ([#{explicit}] : List Int) = some [#{rhs}]
          rw [#{variables.each_index.map { |i| "formula#{i}" }.join(', ')}] <;> grind
      LEAN

      GenAudit.verify(dir, 'run_laws.lean', proof + theorem).merge(
        'candidates' => candidates,
        'scope' => 'symbolic_db_program'
      )
    rescue ArgumentError, KeyError, TypeError, NoMethodError
      { 'status' => 'unknown', 'reason' => 'invalid_inputs' }
    end
  end
end
