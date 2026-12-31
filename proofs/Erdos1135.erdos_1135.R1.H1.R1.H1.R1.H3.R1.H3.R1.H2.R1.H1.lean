import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1

-- Step Erdos1135.erdos_1135.R1.H1.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1135.erdos_1135.R1.H1.R1.H1.R1.H3.R1.H3.R1.H2.R1
-- Credit: @s618392
-- H1 := ∀ (n : ℕ), n % 2 = 0 → 301 < n → n % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ) → n % 262144 ∈ ([139547, 139583, 139591, 139823, 140059, 140103, 140315, 140319, 140359, 140571, 140847, 141083, 141383, 141639, 142111, 142143, 142363, 142367, 142619, 142655, 142663, 142875, 143131, 143387, 143407, 1556

set_option maxHeartbeats 400000 in
theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1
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
