# frozen_string_literal: true

require_relative 'gen_transaction_agreement'

module RailsFormal
  module GenParametricTransaction
    module_function

    LEMMAS = File.read(File.join(__dir__, 'parametric_transaction.lean'), encoding: 'UTF-8').freeze

    def check(target, entry)
      proof = generate(entry.fetch('model'), entry.fetch('transaction_expressions'), entry.fetch('transaction_deltas'))
      return { 'status' => 'unknown', 'reason' => 'unsupported_parametric_transaction' } unless proof

      GenAudit.verify(target, 'parametric_transaction.lean', proof).merge('scope' => 'symbolic_db_program')
    end

    def generate(model, trees, deltas)
      catch(:unsupported) do
        ops = GenTransactionAgreement.program(model)
        commands = model.fetch("threads").first
        db_add_count = commands.count { |cmd| cmd.first == "db_add" }
        return nil unless Array === deltas && deltas.size == db_add_count
        return nil if ops.size > 40

        variables = model.fetch("db").keys.each_index.map { |i| "x#{i}" }
        pair = GenTransactionProof.generate(model, trees)
        return nil unless pair

        delta_index = 0
        ops = ops.map.with_index do |op, i|
          cmd = commands.fetch(i)
          next op unless cmd.first == "db_add"

          k = model.fetch("db").keys.index(cmd[1])
          expr = render(deltas.fetch(delta_index), variables)
          delta_index += 1
          ".dbAdd #{k} (#{expr})"
        end

        yield ops if block_given?
        concrete = model.fetch('db').values.map { |n| "(#{n})" }
        adds = commands.select { |cmd| cmd.first == 'db_add' }
        bindings = deltas.each_with_index.map do |tree, i|
          "theorem deltaExample#{i} : (#{render(tree, concrete)} : Int) = (#{adds[i][2]}) := by decide"
        end.join("\n")
        source = GenTraceWitness::MODEL + "\n" + pair.first.delete_prefix("import Std") + "\nopen TraceWitness\n" + LEMMAS
        theorem = <<~LEAN

          #{bindings}

          theorem allInitialStates (#{variables.join(' ')} : Int) :
              (run { (initial [[#{ops.join(',')}]] 0 []) with db := [#{variables.join(',')}] }
                [#{ops.map { |op| "(0,#{op})" }.join(',')}]).map
                  (fun s => (s.db, s.owner, s.pending, s.saves, s.todo)) =
                some ([#{variables.each_index.map { |i| "result#{i} #{variables.join(' ')}" }.join(',')}],
                  none, [], [], [[]]) := by
            #{tactics(model, ops, variables)}
        LEAN

        source += theorem
        source if source.bytesize <= 131072
      rescue KeyError, TypeError, NoMethodError
        nil
      end
    end

    def tactics(model, ops, variables)
      fields = model.fetch("db").keys
      values = variables.dup
      stack = []
      lines = []

      model.fetch("threads").first.each_with_index do |cmd, i|
        rest = "[" + ops.drop(i + 1).join(",") + "]"

        case cmd.first
        when "begin"
          lines << "rewrite [runStartHead (rest := #{rest})]"
        when "commit"
          lines << "rewrite [runCommitHead (rest := #{rest})]"
        when "savepoint"
          stack << "[#{values.join(',')}]"
          lines << "rewrite [runSaveHead (rest := #{rest})]"
        when "release"
          saved = stack.pop
          tail = "[" + stack.reverse.join(",") + "]"
          lines << "rewrite [runReleaseHead (rest := #{rest}) (saved := #{saved}) (tail := #{tail})]"
        when "db_add"
          k = fields.index(cmd[1])
          lines << "rewrite [runAddHead (rest := #{rest}) (v := #{values[k]})]"
          delta = ops[i].split(" ", 3).last
          values[k] = "(#{values[k]} + #{delta})"
        end
      end

      lines << "all_goals rfl"
      lines.join("\n  ")
    end

    def render(tree, variables, depth=0)
      throw :unsupported if depth > 48
      throw :unsupported unless tree.is_a?(Array) && tree[0].is_a?(String)

      case tree[0]
      when "var"
        throw :unsupported unless tree.length == 2 && tree[1].is_a?(Integer)
        index = tree[1]
        throw :unsupported unless index >= 0 && index < variables.length
        variables.fetch(index)
      when "lit"
        throw :unsupported unless tree.length == 2 && tree[1].is_a?(Integer)
        throw :unsupported if tree[1].bit_length > 1024
        "(#{tree[1]})"
      when "+", "-", "*"
        throw :unsupported unless tree.length == 3
        left = render(tree[1], variables, depth + 1)
        right = render(tree[2], variables, depth + 1)
        "(#{left} #{tree[0]} #{right})"
      else
        throw :unsupported
      end
    end
  end
end
