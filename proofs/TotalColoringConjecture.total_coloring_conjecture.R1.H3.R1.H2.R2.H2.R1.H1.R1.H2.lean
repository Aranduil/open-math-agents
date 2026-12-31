import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1_H2_R2_H2_R1_H1_R1

-- Step TotalColoringConjecture.total_coloring_conjecture.R1.H3.R1.H2.R2.H2.R1.H1.R1.H2: hypothesis H2 of reduction TotalColoringConjecture.total_coloring_conjecture.R1.H3.R1.H2.R2.H2.R1.H1.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f0386e9064f2d9b93bbeb9f2eef3f7e4a08fd914/reductions/TotalColoringConjecture.total_coloring_conjecture.R1.H3.R1.H2.R2.H2.R1.H1.R1.lean

theorem OMA.solution : OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1_H2_R2_H2_R1_H1_R1.H2 := by
  intro n Δ hn _ G _ _ hdeg _ hodd
  have h := G.sum_degrees_eq_twice_card_edges
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  have hz : n % 2 = 0 := by
    have e := congrArg (fun x : ℕ => x % 2) h
    change (n * Δ) % 2 = (2 * G.edgeFinset.card) % 2 at e
    rw [Nat.mul_mod, Nat.mul_mod 2 G.edgeFinset.card, Nat.odd_iff.mp hodd] at e
    simpa using e
  exact (hn hz).elim
