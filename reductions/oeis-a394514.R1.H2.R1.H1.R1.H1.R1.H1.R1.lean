import OMAReductions.R_oeis_a394514_R1_H2_R1_H1_R1_H1_R1

/-!
Bisect H1 at r = 75.
-/

namespace OMA.R_oeis_a394514_R1_H2_R1_H1_R1_H1_R1_H1_R1

open OMA.S_oeis_a394514
open OMA.S_oeis_a394514
open OMA.S_oeis_a394514 A394514F

def H1 : Prop :=
  ∀ r : ℕ, r ≤ 75 → r.Prime → (∀ j : ℕ, 1 ≤ j → ∃ k : ℕ, j * r ∈ terms k) →
    ∀ p : ℕ, p.Prime → ∀ B : ℕ, ∃ n : ℕ,
      B < (terms n).getD 0 0 ∧ p ∣ (terms n).getD 0 0 ∧
        ¬ next (terms n) < (terms n).getD 1 0

def H2 : Prop :=
  ∀ r : ℕ, 75 < r → r ≤ 150 → r.Prime → (∀ j : ℕ, 1 ≤ j → ∃ k : ℕ, j * r ∈ terms k) →
    ∀ p : ℕ, p.Prime → ∀ B : ℕ, ∃ n : ℕ,
      B < (terms n).getD 0 0 ∧ p ∣ (terms n).getD 0 0 ∧
        ¬ next (terms n) < (terms n).getD 1 0

theorem main : H1 → H2 → OMA.R_oeis_a394514_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 r hhi
  by_cases h : r ≤ 75
  · exact h1 r h
  · exact h2 r (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a394514_R1_H2_R1_H1_R1_H1_R1_H1_R1
