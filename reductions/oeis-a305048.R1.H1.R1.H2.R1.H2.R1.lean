import OMAReductions.R_oeis_a305048_R1_H1_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_oeis_a305048_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a305048

def H1 : Prop :=
  ∀ p : ℕ, 600 < p → p ≤ 1200 → Nat.Prime p → 100 < p → p % 4 = 1 → (¬ ∃ a : ℕ, p = 2 ^ a + 1) →
    ∃ k m : ℕ, 5 ^ k + 10 ^ m < p ∧ OMA.S_oeis_a305048.IsPrimitiveRootMod (5 ^ k + 10 ^ m) p

def H2 : Prop :=
  ∀ p : ℕ, 1200 < p → Nat.Prime p → 100 < p → p % 4 = 1 → (¬ ∃ a : ℕ, p = 2 ^ a + 1) →
    ∃ k m : ℕ, 5 ^ k + 10 ^ m < p ∧ OMA.S_oeis_a305048.IsPrimitiveRootMod (5 ^ k + 10 ^ m) p

theorem main : H1 → H2 → OMA.R_oeis_a305048_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 1200
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a305048_R1_H1_R1_H2_R1_H2_R1
