import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1

-- Step CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R1.H2.R1.H3.R1.H1.R1.H1.R1
-- Credit: @s618392
-- H1 := ∀ (n k : ℕ) (b : ℕ → Bool) (o e c : ℕ → ℕ), n % 2 = 0 → 100000 ≤ n → n % 8192 ∈ ([27, 47, 155, 239, 251, 415, 559, 703, 751, 767, 859, 1051, 1179, 1255, 1263, 1275, 1439, 1487, 1583, 1775, 1791, 1883, 2043] : List ℕ) → (0xc7f7d776f7f7d576f6f6d7763777d756c5c5c500c5c5c504c4c4c5040505c504f7f7d576f6f6d7

set_option maxHeartbeats 400000 in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1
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
