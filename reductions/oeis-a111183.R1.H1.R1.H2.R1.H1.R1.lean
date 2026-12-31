import OMAReductions.R_oeis_a111183_R1_H1_R1_H2_R1

/-!
Bisect H1 band (322, 644] at k = 483.
-/

namespace OMA.R_oeis_a111183_R1_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a111183
open OMA.S_oeis_a111183 A111183

def H1 : Prop :=
  ∀ k : ℕ, 322 < k → k ≤ 483 → ∃ x : ℕ, 2 ≤ x ∧ (x + 1).Prime ∧
    (Nat.nth Nat.Prime x : ℤ) - (Nat.nth Nat.Prime (x - 1) : ℤ) = 2 * (k : ℤ)

def H2 : Prop :=
  ∀ k : ℕ, 483 < k → k ≤ 644 → ∃ x : ℕ, 2 ≤ x ∧ (x + 1).Prime ∧
    (Nat.nth Nat.Prime x : ℤ) - (Nat.nth Nat.Prime (x - 1) : ℤ) = 2 * (k : ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a111183_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 483
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a111183_R1_H1_R1_H2_R1_H1_R1
