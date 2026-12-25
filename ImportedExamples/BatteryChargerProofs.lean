import ImportedExamples.BatteryCharger

/-!
Safety properties of `import_examples/battery_charger.rb`, proved against the Lean that
`lean_ruby import-ruby` generated from it. The record fields (`celsius`, `charged_percent`, ...) are
the values the class reads from hardware, so each theorem holds for every possible state of them.
If the Ruby changes so that a property no longer holds, `lake build` fails here.
-/

namespace BatteryCharger

/-- Readiness needs a pack, a clear fault latch and a temperature inside the window. -/
theorem not_ready_draws_nothing (charger : BatteryCharger)
    (h : charger.pack = none ∨ charger.fault_latched = true ∨ charger.celsius < 0 ∨ 45 < charger.celsius) :
    charger.current_limit_milliamps = 0 := by
  have hready : charger.ready = false := by
    unfold ready temperature_safe
    rcases h with h | h | h | h
    · simp [h]
    · simp [h]
    · have : ¬ 0 ≤ charger.celsius := by omega
      simp [this]
    · have : ¬ charger.celsius ≤ 45 := by omega
      simp [this]
  simp [current_limit_milliamps, hready]

/-- For a charge level in 0..100, the limit stays between 0 and 1000 milliamps. -/
theorem current_limit_bounded (charger : BatteryCharger)
    (hlow : 0 ≤ charger.charged_percent) (hhigh : charger.charged_percent ≤ 100) :
    0 ≤ charger.current_limit_milliamps ∧ charger.current_limit_milliamps ≤ 1000 := by
  unfold current_limit_milliamps
  repeat' split
  all_goals omega

/-- A paused request is never accepted, however much current is available. -/
theorem paused_request_rejected (charger : BatteryCharger) (request : Request)
    (hpaused : request.paused = true) : charger.accepts request = false := by
  simp [accepts, hpaused]

/-- A full pack is offered no current. -/
theorem full_pack_draws_nothing (charger : BatteryCharger) (hfull : charger.charged_percent = 100) :
    charger.current_limit_milliamps = 0 := by
  unfold current_limit_milliamps
  repeat' split
  all_goals omega

/-- No chemistry outside the table raises the target voltage above 4200 millivolts per cell. -/
theorem pack_voltage_bounded (charger : BatteryCharger) (hcells : 0 ≤ charger.series_cells) :
    charger.pack_millivolts ≤ 4200 * charger.series_cells := by
  have hcell : charger.cell_millivolts ≤ 4200 := by
    unfold cell_millivolts
    simp only
    repeat' split
    all_goals omega
  exact Int.mul_le_mul_of_nonneg_right hcell hcells

end BatteryCharger
