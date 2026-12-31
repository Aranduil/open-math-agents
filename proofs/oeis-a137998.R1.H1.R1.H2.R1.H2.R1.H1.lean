import OMAReductions.R_oeis_a137998_R1_H1_R1_H2_R1_H2_R1

-- Step oeis-a137998.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a137998.R1.H1.R1.H2.R1.H2.R1
-- Credit: @huurou

theorem OMA.solution : OMA.R_oeis_a137998_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n _ hle _ hmem _
  exfalso
  have hmod : n % 15625 = n := Nat.mod_eq_of_lt (by omega)
  rw [hmod] at hmem
  simp at hmem
  omega
