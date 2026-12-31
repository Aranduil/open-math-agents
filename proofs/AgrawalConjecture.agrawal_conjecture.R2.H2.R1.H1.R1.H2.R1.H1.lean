import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R2_H2_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_AgrawalConjecture_agrawal_conjecture_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro p hlo hhi _ hmod
  have key : ∀ m, m < 601 → 300 < m → ¬ 5 ^ (m - 1) ≡ 1 [MOD m ^ 2] := by
    decide +kernel
  exact key p (by omega) hlo hmod
