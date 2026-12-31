import OMAReductions.R_oeis_a339624_R1_H2_R1_H2_R1_H3_R1_H1_R1

-- Step oeis-a339624.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a339624.R1.H2.R1.H2.R1.H3.R1.H1.R1
-- Credit: @s618392
-- H2 := ∀ n k : ℕ, 150 < n → n ≤ 300 → 25 < n → n ≤ 40 → 40 < k → ¬ Pal (n ^ k)

set_option maxHeartbeats 400000 in
theorem OMA.solution : OMA.R_oeis_a339624_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a339624_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2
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
