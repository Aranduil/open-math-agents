import OMAReductions.R_Erdos70_erdos_70_R3_H2_R1_H2_R1_H2_R1

-- Step Erdos70.erdos_70.R3.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos70.erdos_70.R3.H2.R1.H2.R1.H2.R1
-- Credit: @s618392
-- H1 := ∀ (n : ℕ), n % 2 = 0 → n % 2 ≠ 0 → 2 ≤ n → Odd n → Erdos70.RealCardinalRamsey3 (ω * 2) n

set_option maxHeartbeats 400000 in
theorem OMA.solution : OMA.R_Erdos70_erdos_70_R3_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos70_erdos_70_R3_H2_R1_H2_R1_H2_R1.H1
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
