import ML50IR

/-!
# ML50 IR kernel check

`lake env lean test/ml50ir_lean_check.lean` must succeed.  The Ruby test parses
the output of `#print axioms` and rejects `sorryAx`, so an accidental `sorry`
or an unapproved axiom cannot be reported as a proved ML50 theorem.
-/

#check ML50IR.Memory.read_ok_implies_initialized
#check ML50IR.Memory.alias_symmetric
#check ML50IR.Memory.move_twice_fails
#check ML50IR.Memory.shared_then_mut_fails
#check ML50IR.Memory.realloc_unsupported
#check ML50IR.Memory.c_profile_is_not_rust

#check ML50IR.Functional.captureFixture
#check ML50IR.Functional.strategyDistinguishes
#check ML50IR.Functional.lazy_to_eager_rejected
#check ML50IR.Functional.lazy_to_eager_without_thunks_rejected
#check ML50IR.Functional.unifyOccursCheck
#check ML50IR.Functional.solutionOrderA
#check ML50IR.Functional.loopExhausts

#check ML50IR.Hardware.and4_comm
#check ML50IR.Hardware.scan_preserves_safety_invariant
#check ML50IR.Hardware.inertial_delay_unsupported
#check ML50IR.Hardware.updateOrderDiffers

#check ML50IR.Refinement.readback_compile
#check ML50IR.Refinement.compile_sound
#check ML50IR.Refinement.guarded_ok_implies_guards
#check ML50IR.Refinement.range_guard_sound
#check ML50IR.Refinement.prop_field_erased
#check ML50IR.Refinement.c_rejects_option
#check ML50IR.Refinement.ruby_rejects_function

#check ML50IR.External.gate_verified_implies_all
#check ML50IR.External.gate_not_verified_of_unknown
#check ML50IR.External.gate_not_verified_of_timeout
#check ML50IR.External.gate_not_verified_of_unavailable
#check ML50IR.External.tested_is_not_proved
#check ML50IR.External.aeneas_unavailable

#print axioms ML50IR.Memory.read_ok_implies_initialized
#print axioms ML50IR.Memory.move_twice_fails
#print axioms ML50IR.Functional.lazy_to_eager_rejected
#print axioms ML50IR.Hardware.scan_preserves_safety_invariant
#print axioms ML50IR.Refinement.readback_compile
#print axioms ML50IR.Refinement.compile_sound
#print axioms ML50IR.Refinement.guarded_ok_implies_guards
#print axioms ML50IR.External.gate_verified_implies_all
#print axioms ML50IR.External.gate_not_verified_of_unknown
#print axioms ML50IR.External.tested_is_not_proved

/- Cross-implementation fixture checks. -/
#eval ML50IR.Memory.ubKind? ML50IR.Memory.movedOnce
#eval ML50IR.Functional.strategyDistinguishes
#eval ML50IR.Functional.captureFixture
#eval ML50IR.Functional.solutionNames (ML50IR.Functional.solve ML50IR.Functional.pA ML50IR.Functional.queryP 20) 0
#eval ML50IR.Functional.solutionNames (ML50IR.Functional.solve ML50IR.Functional.pB ML50IR.Functional.queryP 20) 0
#eval ML50IR.Functional.loopExhausts
#eval ML50IR.Hardware.updateOrderDiffers
#eval (ML50IR.Hardware.settle 10 ML50IR.Hardware.acyclicGates ML50IR.Hardware.acyclicInit).2
#eval ML50IR.Hardware.constructSupport ML50IR.Hardware.HdlConstruct.inertialDelay
#eval ML50IR.Hardware.acyclicReport
#eval ML50IR.Hardware.loopReport
#eval ML50IR.Hardware.plcReport
#eval ML50IR.Hardware.updateOrderReport
