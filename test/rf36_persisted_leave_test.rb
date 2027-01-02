# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require "tmpdir"

class Rf36PersistedLeaveTest < Minitest::Test
  MODEL = File.expand_path("fixtures/rf36/RailsD03.lean", __dir__)
  THEOREMS = %w[
    pending_persisted_status_matches_decision
    pending_eligible_approval_persists_effects
    approved_retry_preserves_persisted_effects
  ].freeze

  def lean(source)
    Dir.mktmpdir("rf36-persisted-leave-") do |directory|
      path = File.join(directory, "PersistedLeave.lean")
      File.write(path, source, encoding: "UTF-8")
      Open3.capture2e(ENV.fetch("LEAN_BIN", "lean"), path)
    end
  end

  def test_persisted_transition_theorems_compile_with_standard_axioms
    source = File.read(MODEL, encoding: "UTF-8")
    prints = THEOREMS.map { |name| "#print axioms Rf36RailsD03.#{name}" }.join("\n")
    output, status = lean(source + "\n" + prints + "\n")
    assert status.success?, output
    refute_includes output, "sorryAx"
    THEOREMS.each do |name|
      line = output.lines.find { |candidate| candidate.include?("Rf36RailsD03.#{name}") }
      assert line, "missing axiom report for #{name}"
      assert_equal ["propext"], line.scan(/\b(?:propext|Classical\.choice|Quot\.sound|sorryAx)\b/).uniq
    end
  end

  def test_persisted_effect_claims_keep_their_required_types
    source = File.read(MODEL, encoding: "UTF-8")
    use_sites = <<~LEAN
      open Rf36RailsD03
      example (actor owner : Role) (sameDepartment sameActor : Bool)
          (tenureMonths total used requested actorId : Nat) (state : PersistedApprovalState)
          (hPending : state.approvedBy = none) (hUsed : state.usedDays = used) :
          (persistedApprovalStep actor owner sameDepartment sameActor tenureMonths total requested actorId state).status =
            approveStatus actor owner sameDepartment sameActor tenureMonths total used requested :=
        pending_persisted_status_matches_decision actor owner sameDepartment sameActor
          tenureMonths total used requested actorId state hPending hUsed
      example (actor owner : Role) (sameDepartment : Bool)
          (tenureMonths total requested actorId : Nat) (state : PersistedApprovalState)
          (hAuthorized : roleCanApprove actor owner sameDepartment = true)
          (hPending : state.approvedBy = none)
          (hEligible : approvalEligible tenureMonths total state.usedDays requested = true) :
          (persistedApprovalStep actor owner sameDepartment false tenureMonths total requested actorId state).state =
            { state with usedDays := state.usedDays + requested, approvedBy := some actorId,
                         remainingAfter := some (total - (state.usedDays + requested)),
                         usedAfter := some (state.usedDays + requested),
                         approvedAuditCount := state.approvedAuditCount + 1 } :=
        pending_eligible_approval_persists_effects actor owner sameDepartment tenureMonths total
          requested actorId state hAuthorized hPending hEligible
      example (actor owner : Role) (sameDepartment : Bool)
          (tenureMonths total requested actorId : Nat) (state : PersistedApprovalState)
          (hAuthorized : roleCanApprove actor owner sameDepartment = true)
          (hApproved : state.approvedBy.isSome = true) :
          persistedApprovalStep actor owner sameDepartment false tenureMonths total requested actorId state =
            { state := state, status := 200, replayed := true } :=
        approved_retry_preserves_persisted_effects actor owner sameDepartment tenureMonths total
          requested actorId state hAuthorized hApproved
    LEAN
    output, status = lean(source + "\n" + use_sites)
    assert status.success?, output

    THEOREMS.each do |name|
      changed = source.sub(/^theorem #{name}\b.*?(?=^theorem |^structure |^def |^#print |^end )/m,
                           "theorem #{name} : True := by trivial\n\n")
      refute_equal source, changed
      output, status = lean(changed + "\n" + use_sites)
      refute status.success?, name
      assert_includes output, name
    end
  end
end
