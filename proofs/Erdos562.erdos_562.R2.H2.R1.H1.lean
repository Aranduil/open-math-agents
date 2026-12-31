import OMAReductions.R_Erdos562_erdos_562_R2_H2_R1

-- Step Erdos562.erdos_562.R2.H2.R1.H1: hypothesis H1 of reduction Erdos562.erdos_562.R2.H2.R1
-- Credit: @s618392
-- H1 := ∀ (r : ℕ), r % 2 = 0 → Odd r → 3 ≤ r → (fun n ↦ log^[r - 1] (hypergraphRamsey r n)) =Θ[atTop] (fun n ↦ (n : ℝ))

set_option maxHeartbeats 400000 in
theorem OMA.solution : OMA.R_Erdos562_erdos_562_R2_H2_R1.H1 := by
  unfold OMA.R_Erdos562_erdos_562_R2_H2_R1.H1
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
