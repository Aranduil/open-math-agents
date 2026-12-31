import OMAStatements.S_mo_513707

theorem OMA.solution : type_of% @OMA.S_mo_513707.main := by
  intro G _ a b c d h₁ h₂ h₆ h₇
  have hb : b = 0 := by
    have e : b = ((2 : ℤ) • a - (3 : ℤ) • b + (2 : ℤ) • c) - (2 : ℤ) • (a - (2 : ℤ) • b + c) := by
      module
    rw [e, h₆, h₇]
    simp
  have ha : a = 0 := by
    have e : a = b - (-a + b) := by module
    rw [e, h₁, hb]
    simp
  have hc : c = 0 := by
    have e : c = (a - (2 : ℤ) • b + c) - a + (2 : ℤ) • b := by module
    rw [e, h₇, ha, hb]
    simp
  have hd : d = 0 := by
    have e : d = (-(3 : ℤ) • b + c + d) + (3 : ℤ) • b - c := by module
    rw [e, h₂, hb, hc]
    simp
  exact ⟨ha, hb, hc, hd⟩
