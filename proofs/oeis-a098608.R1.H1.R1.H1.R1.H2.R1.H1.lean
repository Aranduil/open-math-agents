import OMAReductions.R_oeis_a098608_R1_H1_R1_H1_R1_H2_R1

-- Step oeis-a098608.R1.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a098608.R1.H1.R1.H1.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_oeis_a098608_R1_H1_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a098608_R1_H1_R1_H1_R1_H2_R1.H1
  intro m h300 hm600 _ hmem
  exfalso
  have hlt : m % 10000000000 = m := Nat.mod_eq_of_lt (by omega)
  rw [hlt] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  omega
