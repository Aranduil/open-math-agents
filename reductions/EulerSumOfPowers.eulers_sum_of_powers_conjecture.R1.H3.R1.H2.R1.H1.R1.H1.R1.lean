import OMAReductions.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H3_R1_H2_R1_H1_R1

/-!
Bisect H1 at n = 75.
-/

namespace OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H3_R1_H2_R1_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ n k b : ℕ, n ≤ 75 → 8 ≤ n → n < k → 6 ≤ k → Even k →
    ∀ a : Fin n → ℕ, (∀ i, 0 < a i) → (∀ i, a i < b) →
    (Finset.univ : Finset (Fin n)).gcd a = 1 →
    1 ≤ ((Finset.univ : Finset (Fin n)).filter (fun i => Odd (a i))).card →
    ((Finset.univ : Finset (Fin n)).filter (fun i => Odd (a i))).card % 8 = b % 2 →
    ∑ i, (a i) ^ k ≠ b ^ k

def H2 : Prop :=
  ∀ n k b : ℕ, 75 < n → n ≤ 150 → 8 ≤ n → n < k → 6 ≤ k → Even k →
    ∀ a : Fin n → ℕ, (∀ i, 0 < a i) → (∀ i, a i < b) →
    (Finset.univ : Finset (Fin n)).gcd a = 1 →
    1 ≤ ((Finset.univ : Finset (Fin n)).filter (fun i => Odd (a i))).card →
    ((Finset.univ : Finset (Fin n)).filter (fun i => Odd (a i))).card % 8 = b % 2 →
    ∑ i, (a i) ^ k ≠ b ^ k

theorem main : H1 → H2 → OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n k b hhi
  by_cases h : n ≤ 75
  · exact h1 n k b h
  · exact h2 n k b (Nat.lt_of_not_ge h) hhi

end OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H3_R1_H2_R1_H1_R1_H1_R1
