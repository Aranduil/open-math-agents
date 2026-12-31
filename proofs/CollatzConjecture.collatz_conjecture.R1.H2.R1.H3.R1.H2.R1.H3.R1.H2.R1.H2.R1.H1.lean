import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1

-- Step CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.R1
-- Credit: @s618392
-- H1 := ∀ (n k : ℕ) (b : ℕ → Bool) (o e c : ℕ → ℕ), n % 2 = 0 → 100000 ≤ n → n % 8192 ∈ ([2767, 2811, 2847, 2919, 2927, 2943, 3007, 3071, 3239, 3279, 3355, 3375, 3615, 3791, 3871, 3943, 3951, 4031, 4095, 4263, 4303, 4319] : List ℕ) → Nat.testBit 0x5c500c5c5c504c4c4c5040505c504c5c7141313131410141714131717140

set_option maxHeartbeats 400000 in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1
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
