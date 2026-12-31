import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1

-- Step OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ q : ℕ, q ≤ 300 → q%9450 ∈ ([1617, 3507, 5397, 6552, 7287] : List ℕ) →     ∃ k ∈ List.range' 1 (2^(3240*q+209)), OeisA249609.isEvil ((2^(3240*q+209)).choose k) = true

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro q hq hmem
  simp at hmem
  omega
