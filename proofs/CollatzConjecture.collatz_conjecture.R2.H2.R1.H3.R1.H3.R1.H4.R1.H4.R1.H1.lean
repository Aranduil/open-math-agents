import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1

-- Step CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R1.H3.R1.H4.R1.H4.R1.H1: hypothesis H1 of reduction CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R1.H3.R1.H4.R1.H4.R1
-- Credit: @s618392
-- H1 := ∀ (n : ℕ), n % 2 = 0 → 50000 ≤ n → n % 8192 ∈ ([6351, 6463, 6527, 6591, 6759, 6911, 6939, 6975, 7015, 7039, 7163, 7279, 7359, 7487, 7551, 7583, 7615, 7783, 7935, 7963, 7999, 8039, 8063, 8187] : List ℕ) → Nat.testBit 0x82e28262e2e28062e2e2826262628202262820282e28262e2e28062e2e282626fffffffbbffffffbff

set_option maxHeartbeats 400000 in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1.H1 := by
  unfold OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1.H1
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
