import OMAReductions.R_mo_211283_R1_H1_R1_H2_R1_H1_R1

-- Credit: @s618392
-- Vacuous: b = a ^ 12 with a ≥ 3 gives b ≥ 3 ^ 12 = 531441 > 300.

theorem OMA.solution : OMA.R_mo_211283_R1_H1_R1_H2_R1_H1_R1.H2 := by
  rintro b h1 h2 ⟨a, ha, rfl⟩
  exfalso
  have h : 3 ^ 12 ≤ a ^ 12 := Nat.pow_le_pow_left ha 12
  norm_num at h
  omega
