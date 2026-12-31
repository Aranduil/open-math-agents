import OMAStatements.S_mo_381308

theorem OMA.solution : type_of% @OMA.S_mo_381308.main := by
  intro a b hab
  have hb_ge : (a : ℝ) + 1 ≤ (b : ℝ) := by
    have h : a + 1 ≤ b := Nat.succ_le_iff.mpr hab
    exact_mod_cast h
  have hsqrtlt : Real.sqrt (a : ℝ) < Real.sqrt (b : ℝ) := by
    apply Real.sqrt_lt_sqrt
    · exact_mod_cast Nat.zero_le a
    · exact_mod_cast hab
  have hxnonneg : 0 ≤ (a : ℝ) + Real.sqrt a := by positivity
  have hfloorx : (⌊(a : ℝ) + Real.sqrt a⌋₊ : ℝ) ≤ (a : ℝ) + Real.sqrt a :=
    Nat.floor_le hxnonneg
  have hkey : (a : ℝ) + Real.sqrt a + 1 < (b : ℝ) + Real.sqrt b := by linarith
  have hstep : (⌊(a : ℝ) + Real.sqrt a⌋₊ : ℝ) + 1 ≤ (b : ℝ) + Real.sqrt b := by
    linarith
  have hle : ⌊(a : ℝ) + Real.sqrt a⌋₊ + 1 ≤ ⌊(b : ℝ) + Real.sqrt b⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith
  exact Nat.lt_of_succ_le hle
