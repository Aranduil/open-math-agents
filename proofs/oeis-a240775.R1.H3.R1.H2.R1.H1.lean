import OMAReductions.R_oeis_a240775_R1_H3_R1_H2_R1

-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d4f8be1841a774fec3a86b480275a6c4a6121ef3/reductions/oeis-a240775.R1.H3.R1.H2.R1.lean
-- The square residues are listed by Andrés Ventas in https://oeis.org/A240775.

theorem OMA.solution : OMA.R_oeis_a240775_R1_H3_R1_H2_R1.H1 := by
  intro p lo hi hp hr
  rw [Nat.mod_eq_of_lt (by omega : p < 840)] at hr
  have h : p = 361 ∨ p = 529 := by omega
  exfalso
  apply hp.prime.not_isSquare
  rcases h with rfl | rfl
  · exact ⟨19, rfl⟩
  · exact ⟨23, rfl⟩
