import OMAReductions.R_oeis_a007850_R1_H3_R1_H1_R1_H2_R1

-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d4f8be1841a774fec3a86b480275a6c4a6121ef3/reductions/oeis-a007850.R1.H3.R1.H1.R1.H2.R1.lean

theorem OMA.solution : OMA.R_oeis_a007850_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro n _ hi _ _ _ hmany _
  have sub : n.primeFactors ⊆ Finset.range (n + 1) := by
    intro p hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_mem_primeFactors hp))
  have h := Finset.card_le_card sub
  rw [Finset.card_range] at h
  exfalso
  omega
