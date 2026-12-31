import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1

-- Step oeis-a002450.R1.H2.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a002450.R1.H2.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1
-- Credit: @s618392
-- H1 := ∀ n : ℕ, 301 < n → n ≤ 602 → n % 2 = 1 → n % 131072 ∈ ([22779, 22783, 23007, 23023, 23039, 23271, 23279, 23291, 23295, 23519, 23535, 23547, 23551, 23791, 23807, 24031, 24063, 24315, 24319] : List ℕ) → (0x9faffebb8fbffbaf9f29ff9bffaf9fbb774436d6075447d636d4465635524694f5dc7dffdd7cf94ffcdffd7cfddcfd7f

set_option maxHeartbeats 400000 in
theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1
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
  | (intros; aesop; done)
