import OMAReductions.R_OeisA160324_conjecture3_R1_H2_R1_H1_R1_H1_R1

-- Step OeisA160324.conjecture3.R1.H2.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction OeisA160324.conjecture3.R1.H2.R1.H1.R1.H1.R1
-- Credit: @huurou
-- H1 := ∀ p : ℕ, p ≤ 300 → p.Prime → 3838<p → ∀ v<7*p^2, (∀ u<v, OeisA160324.a u<p) → p<OeisA160324.a v → ∃ n, v<n ∧ OeisA160324.a n=p

theorem OMA.solution : OMA.R_OeisA160324_conjecture3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro p hp _ hgt
  omega
