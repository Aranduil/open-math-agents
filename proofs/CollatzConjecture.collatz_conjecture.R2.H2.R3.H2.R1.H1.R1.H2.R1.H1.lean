import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R3_H2_R1_H1_R1_H2_R1

-- Step CollatzConjecture.collatz_conjecture.R2.H2.R3.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction CollatzConjecture.collatz_conjecture.R2.H2.R3.H2.R1.H1.R1.H2.R1
-- Credit: @s618392
-- H1 := ∀ (n : ℕ), n % 2 = 0 → 1000 ≤ n → (n%32=7 ∨ n%32=15 ∨ n%32=27 ∨ n%32=31) → n%3=0 → n%3072 ∈ [63, 111, 159, 231, 255, 303, 327, 447, 495, 543, 615, 639, 831, 927, 1023, 1071, 1095, 1191, 1215, 1263, 1383, 1407, 1503, 1647, 1695, 1767, 1791, 1863, 1959, 1983, 2031, 2079, 2151, 2175, 2271, 2367, 2463, 

set_option maxHeartbeats 400000 in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R3_H2_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R3_H2_R1_H1_R1_H2_R1.H1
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
