# frozen_string_literal: true

require_relative 'gen_transaction_proof'
require_relative 'gen_trace_witness'

module RailsFormal
  module GenTransactionAgreement
    module_function

    def program(model)
      throw :unsupported unless model.is_a?(Hash) && model.keys.sort == %w[db final threads]

      threads = model.fetch("threads")
      throw :unsupported unless threads.is_a?(Array) && threads.size == 1

      commands = threads.first
      throw :unsupported unless commands.is_a?(Array) && (1..256).cover?(commands.size)

      fields = model.fetch("db").keys
      active = false
      depth = 0
      result = commands.map do |cmd|
        throw :unsupported unless cmd.is_a?(Array) && !cmd.empty?

        case cmd.first
        when "begin"
          throw :unsupported unless cmd == ["begin"] && !active
          active = true
          ".startTx"
        when "commit"
          throw :unsupported unless cmd == ["commit"] && active && depth.zero?
          active = false
          ".commit"
        when "savepoint"
          throw :unsupported unless cmd == ["savepoint"] && active
          depth += 1
          ".savepoint"
        when "release"
          throw :unsupported unless cmd == ["release"] && active && depth.positive?
          depth -= 1
          ".release"
        when "db_add"
          throw :unsupported unless cmd.size == 3 && active
          field = cmd[1]
          n = cmd[2]
          throw :unsupported unless fields.include?(field) && n.is_a?(Integer) && n.bit_length <= 1024
          ".dbAdd #{fields.index(field)} (#{n})"
        else
          throw :unsupported
        end
      end

      throw :unsupported if active
      result
    end

    def generate(model, trees)
      catch(:unsupported) do
        ops = program(model)
        pair = GenTransactionProof.generate(model, trees)
        return nil unless pair

        args = model.fetch("db").values.map { |n| "(#{n})" }
        fields = args.each_index.map { |i| "result#{i} #{args.join(' ')}" }

        proof = GenTraceWitness::MODEL + "\n" + pair.first.delete_prefix("import Std") + <<~LEAN

          open TraceWitness
          set_option maxRecDepth 4096
          def concreteProgram : List Op := [#{ops.join(", ")}]
          def concreteStart : State :=
            { (initial [concreteProgram] 0 []) with db := [#{args.join(", ")}] }
          theorem transactionAgreement :
              (run concreteStart (concreteProgram.map (fun op => (0, op)))).map
                (fun s => s.todo == [[]] && s.owner.isNone && s.pending.isEmpty &&
                  s.saves.isEmpty && s.failures == [none] && s.db == [#{fields.join(", ")}]) =
                some true := by decide
        LEAN

        proof if proof.bytesize <= 131072
      rescue KeyError, TypeError, NoMethodError
        nil
      end
    end
  end
end
