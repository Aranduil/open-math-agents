import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H2_R1_H2_R2_H1_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H2_R1_H2_R2_H1_R1_H2_R1

open Matrix Finset
open Matrix Polynomial
open scoped BigOperators Matrix
open Matrix
open scoped BigOperators Matrix Kronecker
open Matrix Polynomial
open scoped BigOperators Matrix Kronecker

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → Odd k → k ≠ 23 → k ≠ 29 →
    ¬ IsPrimePow (4*k-1) → ¬ IsPrimePow (2*k-1) →
    (¬ ∃ q t : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ 4*k = q^t*(q+1)) →
    IsPrimePow k → k % 4 = 1 →
    (¬ ∃ a r : ℕ, IsPrimePow r ∧ (r % 4 = 3 ∨ (r % 4 = 1 ∧ 1 ≤ a)) ∧ k - 1 = 2 ^ a * (r + 1)) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ IsPrimePow (q + 2) ∧ q % 4 = 1 ∧ 4 * k = (q + 1) ^ 2) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧
      (Nat.Prime (q ^ 2 + q + 1) ∨ IsPrimePow (2 * (q ^ 2 + q + 1) + 1)) ∧ k = q ^ 2 + q + 1) →
    (¬ ∃ m : ℕ, ¬ 8 ∣ m ∧ 4 * k = 2 * (5 * 9 ^ m + 1)) → k ≠ 643 →
    ¬ Nat.Prime k →
    ∃ B : Fin (4*k-1) → Finset (Fin (4*k-1)),
      (∀ i, (B i).card = 2*k-1) ∧
      (∀ i j, i ≠ j → ((B i) ∩ (B j)).card = k-1)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → Odd k → k ≠ 23 → k ≠ 29 →
    ¬ IsPrimePow (4*k-1) → ¬ IsPrimePow (2*k-1) →
    (¬ ∃ q t : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ 4*k = q^t*(q+1)) →
    IsPrimePow k → k % 4 = 1 →
    (¬ ∃ a r : ℕ, IsPrimePow r ∧ (r % 4 = 3 ∨ (r % 4 = 1 ∧ 1 ≤ a)) ∧ k - 1 = 2 ^ a * (r + 1)) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ IsPrimePow (q + 2) ∧ q % 4 = 1 ∧ 4 * k = (q + 1) ^ 2) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧
      (Nat.Prime (q ^ 2 + q + 1) ∨ IsPrimePow (2 * (q ^ 2 + q + 1) + 1)) ∧ k = q ^ 2 + q + 1) →
    (¬ ∃ m : ℕ, ¬ 8 ∣ m ∧ 4 * k = 2 * (5 * 9 ^ m + 1)) → k ≠ 643 →
    ¬ Nat.Prime k →
    ∃ B : Fin (4*k-1) → Finset (Fin (4*k-1)),
      (∀ i, (B i).card = 2*k-1) ∧
      (∀ i j, i ≠ j → ((B i) ∩ (B j)).card = k-1)

theorem main : H1 → H2 → OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H2_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 k
  by_cases h : k ≤ 300
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H2_R1_H2_R2_H1_R1_H2_R1
