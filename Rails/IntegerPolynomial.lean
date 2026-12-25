import Lean.Elab.Tactic.Omega

namespace Rails.IntegerPolynomial

/-- The univariate slice of the quadratic feature family, included to pin the
constant/linear/binomial coefficient order independently. -/
def univariateQuadraticEval (c0 c1 cxx x : Int) : Int :=
  c0 + c1 * x + cxx * (x * (x - 1) / 2)

theorem univariate_quadratic_coefficients_eq_of_basis_agree
    (a0 a1 axx b0 b1 bxx : Int)
    (h0 : univariateQuadraticEval a0 a1 axx 0 = univariateQuadraticEval b0 b1 bxx 0)
    (h1 : univariateQuadraticEval a0 a1 axx 1 = univariateQuadraticEval b0 b1 bxx 1)
    (h2 : univariateQuadraticEval a0 a1 axx 2 = univariateQuadraticEval b0 b1 bxx 2) :
    a0 = b0 ∧ a1 = b1 ∧ axx = bxx := by
  simp only [univariateQuadraticEval] at h0 h1 h2
  simp at h0 h1 h2
  omega

/-- The exact two-variable quadratic feature basis used by the Ruby generator:
constant, x, y, choose(x, 2), x*y, choose(y, 2). -/
def quadraticEval
    (c0 c1 c2 cxx cxy cyy x y : Int) : Int :=
  c0 + c1 * x + c2 * y + cxx * (x * (x - 1) / 2) + cxy * (x * y) + cyy * (y * (y - 1) / 2)

/-- Agreement on the coefficient-determining basis probes fixes every
coefficient in the exact basis emitted by `IntegerPolynomial.terms`. -/
theorem quadratic_coefficients_eq_of_basis_agree
    (a0 a1 a2 axx axy ayy b0 b1 b2 bxx bxy byy : Int)
    (h00 : quadraticEval a0 a1 a2 axx axy ayy 0 0 = quadraticEval b0 b1 b2 bxx bxy byy 0 0)
    (h10 : quadraticEval a0 a1 a2 axx axy ayy 1 0 = quadraticEval b0 b1 b2 bxx bxy byy 1 0)
    (h20 : quadraticEval a0 a1 a2 axx axy ayy 2 0 = quadraticEval b0 b1 b2 bxx bxy byy 2 0)
    (h01 : quadraticEval a0 a1 a2 axx axy ayy 0 1 = quadraticEval b0 b1 b2 bxx bxy byy 0 1)
    (h02 : quadraticEval a0 a1 a2 axx axy ayy 0 2 = quadraticEval b0 b1 b2 bxx bxy byy 0 2)
    (h11 : quadraticEval a0 a1 a2 axx axy ayy 1 1 = quadraticEval b0 b1 b2 bxx bxy byy 1 1) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ axx = bxx ∧ axy = bxy ∧ ayy = byy := by
  simp only [quadraticEval] at h00 h10 h20 h01 h02 h11
  simp at h00 h10 h20 h01 h02 h11
  omega

/-- The exact two-variable cubic Newton basis emitted by the Ruby generator:
constant, x, y, choose(x,2), x*y, choose(y,2), choose(x,3),
choose(x,2)*y, x*choose(y,2), choose(y,3). -/
def cubicEval
    (c0 cx cy cxx cxy cyy cxxx cxxy cxyy cyyy x y : Int) : Int :=
  c0 + cx * x + cy * y +
    cxx * (x * (x - 1) / 2) + cxy * (x * y) + cyy * (y * (y - 1) / 2) +
    cxxx * (x * (x - 1) * (x - 2) / 6) +
    cxxy * (x * (x - 1) / 2 * y) +
    cxyy * (x * (y * (y - 1) / 2)) +
    cyyy * (y * (y - 1) * (y - 2) / 6)

/-- The generator's ten multiplicity probes determine every coefficient in
the two-variable cubic Newton basis. -/
theorem cubic_coefficients_eq_of_basis_agree
    (ac0 acx acy acxx acxy acyy acxxx acxxy acxyy acyyy
     bc0 bcx bcy bcxx bcxy bcyy bcxxx bcxxy bcxyy bcyyy : Int)
    (h00 : cubicEval ac0 acx acy acxx acxy acyy acxxx acxxy acxyy acyyy 0 0 =
           cubicEval bc0 bcx bcy bcxx bcxy bcyy bcxxx bcxxy bcxyy bcyyy 0 0)
    (h10 : cubicEval ac0 acx acy acxx acxy acyy acxxx acxxy acxyy acyyy 1 0 =
           cubicEval bc0 bcx bcy bcxx bcxy bcyy bcxxx bcxxy bcxyy bcyyy 1 0)
    (h01 : cubicEval ac0 acx acy acxx acxy acyy acxxx acxxy acxyy acyyy 0 1 =
           cubicEval bc0 bcx bcy bcxx bcxy bcyy bcxxx bcxxy bcxyy bcyyy 0 1)
    (h20 : cubicEval ac0 acx acy acxx acxy acyy acxxx acxxy acxyy acyyy 2 0 =
           cubicEval bc0 bcx bcy bcxx bcxy bcyy bcxxx bcxxy bcxyy bcyyy 2 0)
    (h11 : cubicEval ac0 acx acy acxx acxy acyy acxxx acxxy acxyy acyyy 1 1 =
           cubicEval bc0 bcx bcy bcxx bcxy bcyy bcxxx bcxxy bcxyy bcyyy 1 1)
    (h02 : cubicEval ac0 acx acy acxx acxy acyy acxxx acxxy acxyy acyyy 0 2 =
           cubicEval bc0 bcx bcy bcxx bcxy bcyy bcxxx bcxxy bcxyy bcyyy 0 2)
    (h30 : cubicEval ac0 acx acy acxx acxy acyy acxxx acxxy acxyy acyyy 3 0 =
           cubicEval bc0 bcx bcy bcxx bcxy bcyy bcxxx bcxxy bcxyy bcyyy 3 0)
    (h21 : cubicEval ac0 acx acy acxx acxy acyy acxxx acxxy acxyy acyyy 2 1 =
           cubicEval bc0 bcx bcy bcxx bcxy bcyy bcxxx bcxxy bcxyy bcyyy 2 1)
    (h12 : cubicEval ac0 acx acy acxx acxy acyy acxxx acxxy acxyy acyyy 1 2 =
           cubicEval bc0 bcx bcy bcxx bcxy bcyy bcxxx bcxxy bcxyy bcyyy 1 2)
    (h03 : cubicEval ac0 acx acy acxx acxy acyy acxxx acxxy acxyy acyyy 0 3 =
           cubicEval bc0 bcx bcy bcxx bcxy bcyy bcxxx bcxxy bcxyy bcyyy 0 3) :
    ac0 = bc0 ∧ acx = bcx ∧ acy = bcy ∧ acxx = bcxx ∧ acxy = bcxy ∧ acyy = bcyy ∧
      acxxx = bcxxx ∧ acxxy = bcxxy ∧ acxyy = bcxyy ∧ acyyy = bcyyy := by
  simp only [cubicEval] at h00 h10 h01 h20 h11 h02 h30 h21 h12 h03
  simp at h00 h10 h01 h20 h11 h02 h30 h21 h12 h03
  omega

#print axioms cubic_coefficients_eq_of_basis_agree

/-- The exact three-variable cubic Newton basis emitted by the Ruby generator.
The twenty multiplicity probes determine all twenty coefficients. -/
def cubicThreeEval
    (c0 cx cy cz cxx cxy cxz cyy cyz czz cxxx cxxy cxxz cxyy cxyz cxzz cyyy cyyz cyzz czzz x y z : Int) : Int :=
    c0 * 1 +
    cx * x +
    cy * y +
    cz * z +
    cxx * (x * (x - 1) / 2) +
    cxy * x * y +
    cxz * x * z +
    cyy * (y * (y - 1) / 2) +
    cyz * y * z +
    czz * (z * (z - 1) / 2) +
    cxxx * (x * (x - 1) * (x - 2) / 6) +
    cxxy * (x * (x - 1) / 2) * y +
    cxxz * (x * (x - 1) / 2) * z +
    cxyy * x * (y * (y - 1) / 2) +
    cxyz * x * y * z +
    cxzz * x * (z * (z - 1) / 2) +
    cyyy * (y * (y - 1) * (y - 2) / 6) +
    cyyz * (y * (y - 1) / 2) * z +
    cyzz * y * (z * (z - 1) / 2) +
    czzz * (z * (z - 1) * (z - 2) / 6)

theorem cubic_three_variable_coefficients_eq_of_basis_agree
    (a0 ax ay az axx axy axz ayy ayz azz axxx axxy axxz axyy axyz axzz ayyy ayyz ayzz azzz b0 bx b_y bz bxx bxy bxz byy byz bzz bxxx bxxy bxxz bxyy bxyz bxzz byyy byyz byzz bzzz : Int)
    (h0 : cubicThreeEval a0 ax ay az axx axy axz ayy ayz azz axxx axxy axxz axyy axyz axzz ayyy ayyz ayzz azzz 0 0 0 = cubicThreeEval b0 bx b_y bz bxx bxy bxz byy byz bzz bxxx bxxy bxxz bxyy bxyz bxzz byyy byyz byzz bzzz 0 0 0)
    (h1 : cubicThreeEval a0 ax ay az axx axy axz ayy ayz azz axxx axxy axxz axyy axyz axzz ayyy ayyz ayzz azzz 1 0 0 = cubicThreeEval b0 bx b_y bz bxx bxy bxz byy byz bzz bxxx bxxy bxxz bxyy bxyz bxzz byyy byyz byzz bzzz 1 0 0)
    (h2 : cubicThreeEval a0 ax ay az axx axy axz ayy ayz azz axxx axxy axxz axyy axyz axzz ayyy ayyz ayzz azzz 0 1 0 = cubicThreeEval b0 bx b_y bz bxx bxy bxz byy byz bzz bxxx bxxy bxxz bxyy bxyz bxzz byyy byyz byzz bzzz 0 1 0)
    (h3 : cubicThreeEval a0 ax ay az axx axy axz ayy ayz azz axxx axxy axxz axyy axyz axzz ayyy ayyz ayzz azzz 0 0 1 = cubicThreeEval b0 bx b_y bz bxx bxy bxz byy byz bzz bxxx bxxy bxxz bxyy bxyz bxzz byyy byyz byzz bzzz 0 0 1)
    (h4 : cubicThreeEval a0 ax ay az axx axy axz ayy ayz azz axxx axxy axxz axyy axyz axzz ayyy ayyz ayzz azzz 2 0 0 = cubicThreeEval b0 bx b_y bz bxx bxy bxz byy byz bzz bxxx bxxy bxxz bxyy bxyz bxzz byyy byyz byzz bzzz 2 0 0)
    (h5 : cubicThreeEval a0 ax ay az axx axy axz ayy ayz azz axxx axxy axxz axyy axyz axzz ayyy ayyz ayzz azzz 1 1 0 = cubicThreeEval b0 bx b_y bz bxx bxy bxz byy byz bzz bxxx bxxy bxxz bxyy bxyz bxzz byyy byyz byzz bzzz 1 1 0)
    (h6 : cubicThreeEval a0 ax ay az axx axy axz ayy ayz azz axxx axxy axxz axyy axyz axzz ayyy ayyz ayzz azzz 1 0 1 = cubicThreeEval b0 bx b_y bz bxx bxy bxz byy byz bzz bxxx bxxy bxxz bxyy bxyz bxzz byyy byyz byzz bzzz 1 0 1)
    (h7 : cubicThreeEval a0 ax ay az axx axy axz ayy ayz azz axxx axxy axxz axyy axyz axzz ayyy ayyz ayzz azzz 0 2 0 = cubicThreeEval b0 bx b_y bz bxx bxy bxz byy byz bzz bxxx bxxy bxxz bxyy bxyz bxzz byyy byyz byzz bzzz 0 2 0)
    (h8 : cubicThreeEval a0 ax ay az axx axy axz ayy ayz azz axxx axxy axxz axyy axyz axzz ayyy ayyz ayzz azzz 0 1 1 = cubicThreeEval b0 bx b_y bz bxx bxy bxz byy byz bzz bxxx bxxy bxxz bxyy bxyz bxzz byyy byyz byzz bzzz 0 1 1)
    (h9 : cubicThreeEval a0 ax ay az axx axy axz ayy ayz azz axxx axxy axxz axyy axyz axzz ayyy ayyz ayzz azzz 0 0 2 = cubicThreeEval b0 bx b_y bz bxx bxy bxz byy byz bzz bxxx bxxy bxxz bxyy bxyz bxzz byyy byyz byzz bzzz 0 0 2)
    (h10 : cubicThreeEval a0 ax ay az axx axy axz ayy ayz azz axxx axxy axxz axyy axyz axzz ayyy ayyz ayzz azzz 3 0 0 = cubicThreeEval b0 bx b_y bz bxx bxy bxz byy byz bzz bxxx bxxy bxxz bxyy bxyz bxzz byyy byyz byzz bzzz 3 0 0)
    (h11 : cubicThreeEval a0 ax ay az axx axy axz ayy ayz azz axxx axxy axxz axyy axyz axzz ayyy ayyz ayzz azzz 2 1 0 = cubicThreeEval b0 bx b_y bz bxx bxy bxz byy byz bzz bxxx bxxy bxxz bxyy bxyz bxzz byyy byyz byzz bzzz 2 1 0)
    (h12 : cubicThreeEval a0 ax ay az axx axy axz ayy ayz azz axxx axxy axxz axyy axyz axzz ayyy ayyz ayzz azzz 2 0 1 = cubicThreeEval b0 bx b_y bz bxx bxy bxz byy byz bzz bxxx bxxy bxxz bxyy bxyz bxzz byyy byyz byzz bzzz 2 0 1)
    (h13 : cubicThreeEval a0 ax ay az axx axy axz ayy ayz azz axxx axxy axxz axyy axyz axzz ayyy ayyz ayzz azzz 1 2 0 = cubicThreeEval b0 bx b_y bz bxx bxy bxz byy byz bzz bxxx bxxy bxxz bxyy bxyz bxzz byyy byyz byzz bzzz 1 2 0)
    (h14 : cubicThreeEval a0 ax ay az axx axy axz ayy ayz azz axxx axxy axxz axyy axyz axzz ayyy ayyz ayzz azzz 1 1 1 = cubicThreeEval b0 bx b_y bz bxx bxy bxz byy byz bzz bxxx bxxy bxxz bxyy bxyz bxzz byyy byyz byzz bzzz 1 1 1)
    (h15 : cubicThreeEval a0 ax ay az axx axy axz ayy ayz azz axxx axxy axxz axyy axyz axzz ayyy ayyz ayzz azzz 1 0 2 = cubicThreeEval b0 bx b_y bz bxx bxy bxz byy byz bzz bxxx bxxy bxxz bxyy bxyz bxzz byyy byyz byzz bzzz 1 0 2)
    (h16 : cubicThreeEval a0 ax ay az axx axy axz ayy ayz azz axxx axxy axxz axyy axyz axzz ayyy ayyz ayzz azzz 0 3 0 = cubicThreeEval b0 bx b_y bz bxx bxy bxz byy byz bzz bxxx bxxy bxxz bxyy bxyz bxzz byyy byyz byzz bzzz 0 3 0)
    (h17 : cubicThreeEval a0 ax ay az axx axy axz ayy ayz azz axxx axxy axxz axyy axyz axzz ayyy ayyz ayzz azzz 0 2 1 = cubicThreeEval b0 bx b_y bz bxx bxy bxz byy byz bzz bxxx bxxy bxxz bxyy bxyz bxzz byyy byyz byzz bzzz 0 2 1)
    (h18 : cubicThreeEval a0 ax ay az axx axy axz ayy ayz azz axxx axxy axxz axyy axyz axzz ayyy ayyz ayzz azzz 0 1 2 = cubicThreeEval b0 bx b_y bz bxx bxy bxz byy byz bzz bxxx bxxy bxxz bxyy bxyz bxzz byyy byyz byzz bzzz 0 1 2)
    (h19 : cubicThreeEval a0 ax ay az axx axy axz ayy ayz azz axxx axxy axxz axyy axyz axzz ayyy ayyz ayzz azzz 0 0 3 = cubicThreeEval b0 bx b_y bz bxx bxy bxz byy byz bzz bxxx bxxy bxxz bxyy bxyz bxzz byyy byyz byzz bzzz 0 0 3) :
    a0 = b0 ∧
      ax = bx ∧
      ay = b_y ∧
      az = bz ∧
      axx = bxx ∧
      axy = bxy ∧
      axz = bxz ∧
      ayy = byy ∧
      ayz = byz ∧
      azz = bzz ∧
      axxx = bxxx ∧
      axxy = bxxy ∧
      axxz = bxxz ∧
      axyy = bxyy ∧
      axyz = bxyz ∧
      axzz = bxzz ∧
      ayyy = byyy ∧
      ayyz = byyz ∧
      ayzz = byzz ∧
      azzz = bzzz  := by
  simp only [cubicThreeEval] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  simp at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  omega

#print axioms cubic_three_variable_coefficients_eq_of_basis_agree

/-- Dot product used to interpret a Newton-basis coefficient vector at one
input row. The runtime adapter separately checks both vectors have equal size. -/
def coefficientDot (features coefficients : List Int) : Int :=
  (List.zipWith (· * ·) features coefficients).sum

/-- Contribution of the supplied integer parameters along their corresponding
direction values. A length mismatch is truncated here; callers that model the
runtime family must establish equal lengths at the adapter boundary. -/
def affineOffset : List Int → List Int → Int
  | parameter :: parameters, direction :: directions =>
      parameter * direction + affineOffset parameters directions
  | _, _ => 0

theorem affineOffset_eq_zero_of_all_directions_zero
    (parameters directions : List Int)
    (hzero : ∀ direction ∈ directions, direction = 0) :
    affineOffset parameters directions = 0 := by
  induction parameters generalizing directions with
  | nil => simp [affineOffset]
  | cons parameter parameters ih =>
      cases directions with
      | nil => simp [affineOffset]
      | cons direction directions =>
          have hdirection : direction = 0 := hzero direction (by simp)
          have htail : ∀ value ∈ directions, value = 0 := by
            intro value hvalue
            exact hzero value (by simp [hvalue])
          simp [affineOffset, hdirection, ih directions htail]

/-- Generic row-preservation theorem for the exact affine combination used by
parameterized coefficient families. Origin matches the observed row and every
free direction is in the row's homogeneous kernel, so arbitrary parameters
preserve that observation. -/
theorem parameterized_polynomial_family_preserves_row
    (features origin : List Int) (expected : Int)
    (freeParameters : List Int) (freeDirections : List (List Int))
    (horigin : coefficientDot features origin = expected)
    (hdirections : ∀ direction ∈ freeDirections, coefficientDot features direction = 0) :
    coefficientDot features origin +
        affineOffset freeParameters (freeDirections.map (coefficientDot features)) = expected := by
  have hoffsets : ∀ value ∈ freeDirections.map (coefficientDot features), value = 0 := by
    intro value hvalue
    obtain ⟨direction, hdirection, heq⟩ := List.mem_map.mp hvalue
    rw [← heq]
    exact hdirections direction hdirection
  rw [affineOffset_eq_zero_of_all_directions_zero freeParameters _ hoffsets]
  simpa using horigin

#print axioms affineOffset_eq_zero_of_all_directions_zero
#print axioms parameterized_polynomial_family_preserves_row

end Rails.IntegerPolynomial
