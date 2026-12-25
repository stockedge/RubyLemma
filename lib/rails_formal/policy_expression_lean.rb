# frozen_string_literal: true

require "open3"
require "tmpdir"
require_relative "policy_expression"

module RailsFormal
  # 2 つの式が「原子命題を独立した真偽値とみなしたとき」すべての割当で等価であることを Lean 4 に証明させる。
  # 原子命題（x == 0、s.contains(1)、真偽値変数など）の間の関係（x == 0 と x == 1 は同時に成り立たない等）は使わない。
  # したがってこの証明が通れば、原子の意味に関係なく等価。通らなくても、原子間の関係を使えば等価な場合がある。
  module PolicyExpressionLean
    PE = PolicyExpression
    KERNEL_DECIDE_MAX_ATOMS = 8
    BRUTE_FORCE_MAX_ATOMS = 16
    LEAN_TIMEOUT_SECONDS = 120
    STANDARD_AXIOMS = %w[propext Classical.choice Quot.sound].freeze
    BV_DECIDE_AXIOM = /\._native\.bv_decide\.ax_\d+_\d+\z/

    module_function

    # Parse Lean's `#print axioms` line. A missing line is not a pass: the
    # caller cannot know the axiom closure without it.
    def axiom_closure(output)
      prefix = "'policy_expressions_equivalent' "
      # Lean wraps long lists (notably bv_decide) after commas.
      records = output.gsub(/,\r?\n[ \t]+/, ", ").lines.map(&:strip).select { |line| line.start_with?(prefix) }
      return nil unless records.one?

      record = records.first.delete_prefix(prefix)
      return [] if record == "does not depend on any axioms"

      match = record.match(/\Adepends on axioms: \[([^\[\]]+)\]\z/)
      return nil unless match

      names = match[1].split(",", -1).map(&:strip)
      names unless names.any?(&:empty?)
    end

    def standard_axioms?(axioms)
      axioms.is_a?(Array) && (axioms - STANDARD_AXIOMS).empty?
    end

    # `bv_decide` emits a generated native axiom. It is not a kernel-only
    # proof, so the result stays `proved_by_bv_decide`; `sorryAx` and every
    # other non-standard axiom remain rejected on both paths.
    def allowed_axioms?(axioms, used_bv_decide: false)
      return false unless axioms.is_a?(Array)

      extra = axioms - STANDARD_AXIOMS
      return extra.empty? unless used_bv_decide

      extra.all? { |name| name.match?(BV_DECIDE_AXIOM) }
    end

    # a != b は not(a == b) に直し、同じ命題を別の形で書いた式が同じ原子を共有するようにする。
    def normalize(node)
      case node
      in PE::Compare("!=", left, right) then PE::Not.new(PE::Compare.new("==", left, right))
      in PE::Not(operand) then PE::Not.new(normalize(operand))
      in PE::And(left, right) then PE::And.new(normalize(left), normalize(right))
      in PE::Or(left, right) then PE::Or.new(normalize(left), normalize(right))
      else node
      end
    end

    def lean_expression(node, atom_names)
      case node
      in PE::Literal(true) then "true"
      in PE::Literal(false) then "false"
      in PE::Not(operand) then "(!#{lean_expression(operand, atom_names)})"
      in PE::And(left, right) then "(#{lean_expression(left, atom_names)} && #{lean_expression(right, atom_names)})"
      in PE::Or(left, right) then "(#{lean_expression(left, atom_names)} || #{lean_expression(right, atom_names)})"
      else atom_names.fetch(PE.to_quint(node))
      end
    end

    def atom_table(*trees)
      keys = trees.flat_map { |tree| PE.atoms(tree).reject { _1.is_a?(PE::Literal) }.map { PE.to_quint(_1) } }.uniq
      keys.each_with_index.to_h { |key, index| [key, "a#{index}"] }
    end

    def lean_source(left_source, right_source)
      left = normalize(PE.parse(left_source))
      right = normalize(PE.parse(right_source))
      atoms = atom_table(left, right)
      names = atoms.values
      binders = names.empty? ? "" : "∀ (#{names.join(' ')} : Bool), "
      statement = "#{binders}#{lean_expression(left, atoms)} = #{lean_expression(right, atoms)}"
      use_sat = names.length > KERNEL_DECIDE_MAX_ATOMS
      proof = use_sat ? "by\n  intro #{names.join(' ')}\n  bv_decide" : "by decide"
      header = use_sat ? "import Std.Tactic.BVDecide\n\n" : ""
      comment = atoms.map { |quint, name| "-- #{name} := #{quint}" }.join("\n")
      source = "#{header}#{comment}\ntheorem policy_expressions_equivalent : #{statement} := #{proof}\n\n#print axioms policy_expressions_equivalent\n"
      { source:, atoms:, left:, right:, used_bv_decide: use_sat }
    end

    # 割当の総当たり。Lean と独立に、等価でない場合の反例を出す。
    def counterexample(left, right, atoms)
      return nil if atoms.length > BRUTE_FORCE_MAX_ATOMS

      keys = atoms.keys
      (0...(1 << keys.length)).each do |bits|
        assignment = keys.each_with_index.to_h { |key, index| [key, bits[index] == 1] }
        return assignment if boolean_value(left, assignment) != boolean_value(right, assignment)
      end
      nil
    end

    def boolean_value(node, assignment)
      case node
      in PE::Literal(value) then value
      in PE::Not(operand) then !boolean_value(operand, assignment)
      in PE::And(left, right) then boolean_value(left, assignment) && boolean_value(right, assignment)
      in PE::Or(left, right) then boolean_value(left, assignment) || boolean_value(right, assignment)
      else assignment.fetch(PE.to_quint(node))
      end
    end

    # @return [Hash] status: proved_by_kernel_decide | proved_by_bv_decide | not_propositionally_equivalent | lean_error
    def prove(left_source, right_source, lean_bin: ENV.fetch("LEAN_BIN", "lean"), source_path: nil)
      emitted = lean_source(left_source, right_source)
      Dir.mktmpdir("policy-lean") do |directory|
        path = source_path || File.join(directory, "PolicyEquivalence.lean")
        File.write(path, emitted.fetch(:source))
        output, status = Open3.capture2e(lean_bin, path)
        return classify(emitted, output, status)
      end
    end

    def classify(emitted, output, status)
      base = { "atoms" => emitted.fetch(:atoms), "lean_source" => emitted.fetch(:source) }
      if status.success? && !output.include?("error")
        axioms = axiom_closure(output)
        unless allowed_axioms?(axioms, used_bv_decide: emitted.fetch(:used_bv_decide))
          return base.merge("status" => "unsafe_axioms",
                            "axioms" => axioms || [],
                            "lean_output" => output.lines.first(12).join)
        end
        return base.merge("status" => emitted.fetch(:used_bv_decide) ? "proved_by_bv_decide" : "proved_by_kernel_decide",
                          "axioms" => axioms)
      end

      counterexample = counterexample(emitted.fetch(:left), emitted.fetch(:right), emitted.fetch(:atoms))
      if counterexample
        return base.merge("status" => "not_propositionally_equivalent", "counterexample_atoms" => counterexample,
                          "lean_output" => output.lines.first(6).join)
      end

      base.merge("status" => "lean_error", "lean_output" => output.lines.first(12).join)
    end
  end
end
