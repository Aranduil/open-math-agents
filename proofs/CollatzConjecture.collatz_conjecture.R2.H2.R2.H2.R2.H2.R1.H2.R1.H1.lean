import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R2_H2_R1_H2_R1

-- Step CollatzConjecture.collatz_conjecture.R2.H2.R2.H2.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction CollatzConjecture.collatz_conjecture.R2.H2.R2.H2.R2.H2.R1.H2.R1
-- Credit: @s618392
-- H1 := ∀ (n : ℕ), n % 2 = 0 → 2000 < n → n % 256 ∈ ([31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255] : List ℕ) → n % 3 ≠ 2 → ∃ k : ℕ, 0 < k ∧ ((Finset.range (1955 * k)).filter (fun i => collatzStep^[i] n % 2 = 1)).card ≤ 755 * k

set_option maxHeartbeats 400000 in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R2_H2_R1_H2_R1.H1 := by
  unfold OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R2_H2_R1_H2_R1.H1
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
