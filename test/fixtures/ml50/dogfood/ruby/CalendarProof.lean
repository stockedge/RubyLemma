import Calendar

namespace Calendar

theorem shift_days (date : RubyDateValue) (days : Int) :
    (shift date days).ajd_numerator = date.ajd_numerator + days * date.ajd_denominator ∧
    (shift date days).ajd_denominator = date.ajd_denominator := by
  exact ⟨rfl, rfl⟩

theorem retreat_days (date : RubyDateValue) (days : Int) :
    (retreat date days).ajd_numerator = date.ajd_numerator - days * date.ajd_denominator ∧
    (retreat date days).ajd_denominator = date.ajd_denominator := by
  exact ⟨rfl, rfl⟩

theorem retreat_shift (date : RubyDateValue) (days : Int) :
    retreat (shift date days) days = date := by
  cases date
  simp [shift, retreat, Int.add_sub_cancel]

theorem shift_retreat (date : RubyDateValue) (days : Int) :
    shift (retreat date days) days = date := by
  cases date
  simp [shift, retreat, Int.sub_add_cancel]

#print axioms shift_days
#print axioms retreat_days
#print axioms retreat_shift
#print axioms shift_retreat

end Calendar
