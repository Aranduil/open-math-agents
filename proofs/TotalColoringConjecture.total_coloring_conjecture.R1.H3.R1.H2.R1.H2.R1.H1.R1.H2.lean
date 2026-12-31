import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1_H2_R1_H2_R1_H1_R1

-- Step TotalColoringConjecture.total_coloring_conjecture.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction TotalColoringConjecture.total_coloring_conjecture.R1.H3.R1.H2.R1.H2.R1.H1.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f0b43ff788e40d965079fb40d6bb2073f032327f/reductions/TotalColoringConjecture.total_coloring_conjecture.R1.H3.R1.H2.R1.H2.R1.H1.R1.lean
-- Credit: @MonMothma1ABY
-- H2 := ∀ (n : ℕ), n % 2 ≠ 0 → n ≤ 300 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],     (∀ v : Fin n, G.degree v = 7) → G.totalChromaticNumber ≤ 9

/-! The handshaking lemma forces every 7-regular graph to have even order. -/

theorem OMA.solution : OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro n hodd _ G _ hdeg
  have hs := G.sum_degrees_eq_twice_card_edges
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
  exact (hodd (by omega)).elim
