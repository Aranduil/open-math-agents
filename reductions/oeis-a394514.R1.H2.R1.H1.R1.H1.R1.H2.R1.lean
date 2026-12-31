import OMAReductions.R_oeis_a394514_R1_H2_R1_H1_R1_H1_R1

/-!
Refine H2 at r = 300.
-/

namespace OMA.R_oeis_a394514_R1_H2_R1_H1_R1_H1_R1_H2_R1

open OMA.S_oeis_a394514
open OMA.S_oeis_a394514
open OMA.S_oeis_a394514 A394514F

def H1 : Prop :=
  ∀ r : ℕ, 150 < r → r ≤ 300 → r ≤ 300 → r.Prime → (∀ j : ℕ, 1 ≤ j → ∃ k : ℕ, j * r ∈ terms k) →
    ∀ p : ℕ, p.Prime → ∀ B : ℕ, ∃ n : ℕ,
      B < (terms n).getD 0 0 ∧ p ∣ (terms n).getD 0 0 ∧
        ¬ next (terms n) < (terms n).getD 1 0

def H2 : Prop :=
  ∀ r : ℕ, 300 < r → r ≤ 300 → r.Prime → (∀ j : ℕ, 1 ≤ j → ∃ k : ℕ, j * r ∈ terms k) →
    ∀ p : ℕ, p.Prime → ∀ B : ℕ, ∃ n : ℕ,
      B < (terms n).getD 0 0 ∧ p ∣ (terms n).getD 0 0 ∧
        ¬ next (terms n) < (terms n).getD 1 0

theorem main : H1 → H2 → OMA.R_oeis_a394514_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 r hlo
  by_cases h : r ≤ 300
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h)

end OMA.R_oeis_a394514_R1_H2_R1_H1_R1_H1_R1_H2_R1
