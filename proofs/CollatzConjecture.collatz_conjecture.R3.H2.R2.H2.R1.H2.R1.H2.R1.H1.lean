import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1

-- Step CollatzConjecture.collatz_conjecture.R3.H2.R2.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction CollatzConjecture.collatz_conjecture.R3.H2.R2.H2.R1.H2.R1.H2.R1
-- Credit: @s618392
-- H1 := ∀ (u : ℕ), u % 2 = 0 → 300 < u → (u % 96 = 17 ∨ u % 96 = 49 ∨ u % 384 = 325) → ∃ d N : ℕ, 0 < d ∧ ∀ X : ℕ, N ≤ X → X ≤ d * ((Finset.range X).filter (fun k => ∃ t : ℕ, collatzStep^[t] (2 * k + 1) = u)).card

set_option maxHeartbeats 400000 in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1.H1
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
