import OMAReductions.R_oeis_a035486_R1_H3_R1

-- Credit: @s618392
open OMA.S_oeis_a035486 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a035486_R1_H3_R1.H1 := by
  intro n a b
  have := (by decide +kernel : (List.range' 1 18).all fun n => (List.range' 1 169).any (diag · == n))
  simp [List.mem_range'_1] at this
  obtain ⟨i, c, d⟩ := this n a (by omega)
  exact ⟨i, c.1, by omega, d⟩
