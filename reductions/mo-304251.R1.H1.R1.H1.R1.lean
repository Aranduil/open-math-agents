import OMAReductions.R_mo_304251_R1_H1_R1

/-!
Bisect H1 at k = 150.
-/

namespace OMA.R_mo_304251_R1_H1_R1_H1_R1

open OMA.S_mo_304251
open scoped BigOperators

def H1 : Prop :=
  ∀ k m : ℕ, k ≤ 150 → 10 ≤ k → Even k → ¬ Nat.Prime (k - 1) →
    k + 5 ≤ m → 2 * (m + 1) ^ 2 < k ^ 4 →
    6 ∣ Nat.choose (k + m + 1) (2 * k + 1) →
    (m - k) * (m + k + 2) ∣ Nat.descFactorial (3 * k + 1) k →
    OMA.S_mo_304251.racahSum k m ≠ 0

def H2 : Prop :=
  ∀ k m : ℕ, 150 < k → k ≤ 300 → 10 ≤ k → Even k → ¬ Nat.Prime (k - 1) →
    k + 5 ≤ m → 2 * (m + 1) ^ 2 < k ^ 4 →
    6 ∣ Nat.choose (k + m + 1) (2 * k + 1) →
    (m - k) * (m + k + 2) ∣ Nat.descFactorial (3 * k + 1) k →
    OMA.S_mo_304251.racahSum k m ≠ 0

theorem main : H1 → H2 → OMA.R_mo_304251_R1_H1_R1.H1 := by
  intro h1 h2 k m hhi
  by_cases h : k ≤ 150
  · exact h1 k m h
  · exact h2 k m (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_304251_R1_H1_R1_H1_R1
