import OMAReductions.R_mo_268590_R1_H2_R1_H1_R1_H2_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_mo_268590_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro N b _ hi hb len
  have pow : b ^ 6 ≤ N := (Nat.lt_digits_length_iff (by omega : 1 < b) N).mp len
  have lower : 46656 ≤ b ^ 6 := Nat.pow_le_pow_left hb 6
  omega
