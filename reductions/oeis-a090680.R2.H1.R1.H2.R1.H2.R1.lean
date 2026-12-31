import OMAReductions.R_oeis_a090680_R2_H1_R1_H2_R1

/-!
Refine H2 at n = 5200.
-/

namespace OMA.R_oeis_a090680_R2_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a090680

def H1 : Prop :=
  ∀ n : ℕ, 2600 < n → n ≤ 5200 → Even n →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n

def H2 : Prop :=
  ∀ n : ℕ, 5200 < n → Even n →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n

theorem main : H1 → H2 → OMA.R_oeis_a090680_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 5200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a090680_R2_H1_R1_H2_R1_H2_R1
