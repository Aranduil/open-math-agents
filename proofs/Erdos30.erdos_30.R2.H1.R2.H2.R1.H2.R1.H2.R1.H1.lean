import OMAReductions.R_Erdos30_erdos_30_R2_H1_R2_H2_R1_H2_R1_H2_R1

-- Step Erdos30.erdos_30.R2.H1.R2.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos30.erdos_30.R2.H1.R2.H2.R1.H2.R1.H2.R1
-- Credit: @s618392
-- H1 := ∀ (e : ℝ), e < 0 → 0 < e → 0 < e → e ≤ 1 / 2 → ∀ᶠ n : ℕ in atTop, (∀ j < n, (j : ℝ) - (Erdos30.h (j ^ 2) : ℝ) < (n : ℝ) - (Erdos30.h (n ^ 2) : ℝ)) → ∃ u p : ℕ, p.Prime ∧ n < p ∧ u + p = 2 * n ∧ (Erdos30.h (u ^ 2) : ℝ) + (Erdos30.h (p ^ 2) : ℝ) ≤ 2 * (Erdos30.h (n ^ 2) : ℝ) + (n : ℝ) ^ e

set_option maxHeartbeats 400000 in
theorem OMA.solution : OMA.R_Erdos30_erdos_30_R2_H1_R2_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos30_erdos_30_R2_H1_R2_H2_R1_H2_R1_H2_R1.H1
  first
  | decide
  | (intros; omega)
  | (intros; simp only [Nat.odd_iff, Nat.even_iff] at *; omega)
  | (intros; norm_num at *; done)
  | (intros; norm_num at * <;> omega)
  | (intros; simp_all; done)
  | (intros; simp_all <;> omega)
  | (intros; contradiction)
  | (intros; exfalso; omega)
  | (intros; norm_num [Nat.odd_iff, Nat.even_iff] at *; omega)
  | (intros; simp_all [Nat.odd_iff, Nat.even_iff] <;> omega)
  | (intros; linarith)
  | (intros; nlinarith)
  | (intros; positivity)
  | (intros; tauto)
  | (intros; subst_vars; decide)
  | trivial
  | (intros; rfl)
  | (intros; aesop; done)
