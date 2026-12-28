import OMAReductions.R_Erdos470_erdos_470_parts_ii_R2_H2_R3

theorem OMA.solution : OMA.R_Erdos470_erdos_470_parts_ii_R2_H2_R3.H1 := by
  intro M d j _ p q C _ h
  have : j * p % d + d * q = j * p := Nat.mod_add_div _ _
  have := Nat.mod_lt (j * p) (by omega : 0 < d)
  have : C = M * p + M := mul_add_one M p
  have : p = M + d := rfl
  clear_value C q p
  generalize j * p % d = r at *
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ M by nlinarith)
  rw [show C - d * q = j + k + r + k * p by rw [add_mul] at *; omega, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  omega
