# frozen_string_literal: true

require "json"
require "minitest/autorun"
require "open3"
require "tmpdir"
require_relative "fixtures/rf36/neutral_policy"

class Rf36LeanTest < Minitest::Test
  ROOT = File.expand_path("fixtures/rf36", __dir__)
  MODEL = File.join(ROOT, "NeutralPolicy.lean")

  def check_lean(source)
    Dir.mktmpdir do |dir|
      file = File.join(dir, "Cases.lean")
      File.write(file, source, encoding: "UTF-8")
      Open3.capture2e(ENV.fetch("LEAN_BIN", "lean"), file)
    end
  end

  def test_lean_and_ruby_match_each_fixed_control
    rows = JSON.parse(File.read(File.join(ROOT, "independent_expectation.json")))
               .fetch("expectation").fetch("policy_cases")
    assert_equal 13, rows.size
    source = File.read(MODEL, encoding: "UTF-8")
    rows.each do |id, row|
      args = row.fetch("call")
      observed = begin
        { "allowed" => Rf36NeutralPolicy.approve?(**args.transform_keys(&:to_sym)) }
      rescue ArgumentError
        { "error_class" => "ArgumentError" }
      end
      assert_equal row.fetch("expected"), observed, id
      strings = %w[role actor_tenant request_tenant].map do |name|
        value = args.fetch(name)
        raise "invalid fixture string" unless value.match?(/\A[a-zA-Z0-9_-]+\z/)

        value.inspect
      end
      numbers = %w[actor_id requester_id total used requested].map do |name|
        value = args.fetch(name)
        value.is_a?(Integer) ? "(some (#{value}))" : "none"
      end
      result = observed.key?("allowed") ? "some #{observed.fetch('allowed')}" : "none"
      source << "\nexample : Rf36NeutralPolicy.decideLeave #{(strings + numbers).join(' ')} = #{result} := by decide\n"
    end
    output, status = check_lean(source)
    assert status.success?, output
    refute_includes output, "sorryAx"
  end

  def test_strict_balance_mutation_breaks_the_approval_theorem
    source = File.read(MODEL, encoding: "UTF-8")
    mutated = source.sub("q ≤ t - u", "q < t - u")
    refute_equal source, mutated
    output, status = check_lean(mutated)
    refute status.success?
    assert_includes output, "omega could not prove"
  end

  def test_a_provable_but_different_target_does_not_match_the_required_type
    source = File.read(MODEL, encoding: "UTF-8")
    required = <<~LEAN
      open Rf36NeutralPolicy
      example (role x y : String) (a r t u q : Int) :
          decideLeave role x y (some a) (some r) (some t) (some u) (some q) = some true ↔
            role = "manager" ∧ x = y ∧ a ≠ r ∧ 0 ≤ u ∧ 0 < q ∧ u + q ≤ t :=
        approval_iff role x y a r t u q
    LEAN
    output, status = check_lean(source + required)
    assert status.success?, output
    changed = source.sub(/theorem approval_iff.*?(?=theorem invalid_iff)/m,
                         "theorem approval_iff : True := by trivial\n\n")
    output, status = check_lean(changed)
    assert status.success?, output
    output, status = check_lean(changed + required)
    refute status.success?
    assert_includes output, "approval_iff"
  end

  def test_required_types_survive_independent_rechecking
    policy = File.read(MODEL, encoding: "UTF-8")
    effects = File.read(File.join(ROOT, "LeaveEffects.lean"), encoding: "UTF-8")
    contracts = {
      "invalid_iff" => [policy, "Rf36NeutralPolicy", <<~LEAN],
        example (role x y : String) (a r t u q : Int) :
            decideLeave role x y (some a) (some r) (some t) (some u) (some q) = none ↔
              u < 0 ∨ t < u ∨ q ≤ 0 :=
          invalid_iff role x y a r t u q
      LEAN
      "noninteger_request" => [policy, "Rf36NeutralPolicy", <<~LEAN],
        example (role x y : String) (a r t u : Option Int) :
            decideLeave role x y a r t u none = none :=
          noninteger_request role x y a r t u
      LEAN
      "ordered_effects" => [effects, "Rf36NeutralPolicy", <<~LEAN],
        example (approved : Bool) :
            effects approved = if approved then
              ["request_read", "employee_read", "request_update", "audit_insert", "transaction_commit"]
            else
              ["request_read", "employee_read", "audit_insert", "transaction_rollback"] :=
          ordered_effects approved
      LEAN
      "create_created_iff" => [File.read(File.join(ROOT, "RailsD03.lean"), encoding: "UTF-8"),
                               "Rf36RailsD03", <<~LEAN],
        example (actor owner : Role) (sameDepartment sameActor : Bool)
            (tenureMonths total used requested : Nat)
            (h : createStatus actor owner sameDepartment sameActor tenureMonths total used requested = 201) :
            sameActor = true ∧ 6 ≤ tenureMonths ∧ 0 < requested ∧ used + requested ≤ total :=
          (create_created_iff actor owner sameDepartment sameActor tenureMonths total used requested).mp h
      LEAN
      "approval_approved_iff" => [File.read(File.join(ROOT, "RailsD03.lean"), encoding: "UTF-8"),
                                  "Rf36RailsD03", <<~LEAN]
        example (actor owner : Role) (sameDepartment sameActor : Bool)
            (tenureMonths total used requested : Nat)
            (h : approveStatus actor owner sameDepartment sameActor tenureMonths total used requested = 200) :
            sameActor = false ∧
              (actor = .admin ∨ actor = .manager ∧ owner = .member ∧ sameDepartment = true) ∧
              6 ≤ tenureMonths ∧ 0 < requested ∧ used + requested ≤ total :=
          (approval_approved_iff actor owner sameDepartment sameActor tenureMonths total used requested).mp h
      LEAN
    }
    contracts.each do |name, (source, namespace, required)|
      witness = "\nopen #{namespace}\n#{required}"
      output, status = check_lean(source + witness)
      assert status.success?, output

      # A valid proof of True must compile alone and fail at the required use site.
      changed = source.sub(/^theorem #{name}\b.*?(?=^theorem |^structure |^def |^#print |^end )/m,
                           "theorem #{name} : True := by trivial\n\n")
      refute_equal source, changed
      output, status = check_lean(changed)
      assert status.success?, output
      output, status = check_lean(changed + witness)
      refute status.success?, name
      assert_includes output, name
    end
  end

  def test_reported_axiom_dependencies_of_all_six_theorems
    reports = {
      "NeutralPolicy.lean" => ["Rf36NeutralPolicy", {
        "approval_iff" => %w[propext Classical.choice Quot.sound],
        "invalid_iff" => %w[propext Quot.sound],
        "noninteger_request" => %w[propext]
      }],
      "LeaveEffects.lean" => ["Rf36NeutralPolicy", { "ordered_effects" => [] }],
      "RailsD03.lean" => ["Rf36RailsD03", {
        "create_created_iff" => %w[propext Classical.choice Quot.sound],
        "approval_approved_iff" => %w[propext Classical.choice Quot.sound]
      }]
    }
    reports.each do |file, (expected_namespace, expected)|
      output, status = check_lean(File.read(File.join(ROOT, file), encoding: "UTF-8"))
      assert status.success?, output
      output.each_line do |line|
        next if line.strip.empty?

        match = line.strip.match(/\A'(Rf36\w+)\.(\w+)' (?:does not depend on any axioms|depends on axioms: \[(.+)\])\z/)
        assert match, "#{file}: unexpected Lean output: #{line}"
        namespace, name, axioms = match.captures
        assert_equal expected_namespace, namespace, "#{file}: wrong theorem namespace"
        assert expected.key?(name), "#{file}: unexpected or repeated theorem #{name}"
        assert_equal expected.delete(name).sort, axioms.to_s.split(", ").sort, name
      end
      assert_empty expected, "#{file}: missing Lean dependency reports"
    end
  end
end
