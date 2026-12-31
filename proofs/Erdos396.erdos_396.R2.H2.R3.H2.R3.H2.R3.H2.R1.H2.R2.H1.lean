import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R1_H2_R2

/- A base-`p` digit of `n` that is at least `p / 2` gives a carry at the next position. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R1_H2_R2.H1 := by
  intro p n hp hr
  obtain ⟨r, h⟩ := hr
  refine ⟨r + 1, by omega, ?_⟩
  rw [Nat.mod_pow_succ, pow_succ]
  have := Nat.mul_le_mul_left (p ^ r) h
  nlinarith [Nat.zero_le (n % p ^ r)]
