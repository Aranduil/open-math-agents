import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R2_H4_R1_H2_R1_H2_R1

-- Step Erdos1135.erdos_1135.R1.H1.R2.H4.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1135.erdos_1135.R1.H1.R2.H4.R1.H2.R1.H2.R1
-- Credit: @s618392
-- H1 := ∀ (n : ℕ), n % 2 = 0 → 301 < n → n % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ) → n % 8192 ∈ ([2119, 2139, 2151, 2159, 2175, 2207, 2215, 2255, 2279, 2287, 2299, 2303, 2367, 2375, 2407, 2459, 2463, 2495, 2511, 2527, 2535, 2543, 2559, 2651, 2671, 2687, 2715, 2719, 2727, 2751, 2767, 2791, 2799, 2811, 28

set_option maxHeartbeats 400000 in
theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R2_H4_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos1135_erdos_1135_R1_H1_R2_H4_R1_H2_R1_H2_R1.H1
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
