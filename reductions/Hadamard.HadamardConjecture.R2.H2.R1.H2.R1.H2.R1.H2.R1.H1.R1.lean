import OMAReductions.R_Hadamard_HadamardConjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 at p = 150.
-/

namespace OMA.R_Hadamard_HadamardConjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 150 → ∀ [NeZero p], p.Prime → 23 < p → p % 4 = 3 →
    ¬ IsPrimePow (4 * p - 1) → ¬ IsPrimePow (2 * p - 1) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ p = q ^ 2 + q + 1) →
    p % 8 = 7 →
    ∃ a b c d : ZMod p → ℤ,
      (∀ x, a x = 1 ∨ a x = -1) ∧ (∀ x, b x = 1 ∨ b x = -1) ∧
      (∀ x, c x = 1 ∨ c x = -1) ∧ (∀ x, d x = 1 ∨ d x = -1) ∧
      4 * (p:ℤ) ≤ (∑ x, a x)^2 + (∑ x, b x)^2 + (∑ x, c x)^2 + (∑ x, d x)^2 ∧
      ∀ k, k ≠ 0 →
        (∑ t, (a t * a (t+k) + b t * b (t+k) + c t * c (t+k) + d t * d (t+k))) ≤ 0

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in

def H2 : Prop :=
  ∀ p : ℕ, 150 < p → p ≤ 300 → ∀ [NeZero p], p.Prime → 23 < p → p % 4 = 3 →
    ¬ IsPrimePow (4 * p - 1) → ¬ IsPrimePow (2 * p - 1) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ p = q ^ 2 + q + 1) →
    p % 8 = 7 →
    ∃ a b c d : ZMod p → ℤ,
      (∀ x, a x = 1 ∨ a x = -1) ∧ (∀ x, b x = 1 ∨ b x = -1) ∧
      (∀ x, c x = 1 ∨ c x = -1) ∧ (∀ x, d x = 1 ∨ d x = -1) ∧
      4 * (p:ℤ) ≤ (∑ x, a x)^2 + (∑ x, b x)^2 + (∑ x, c x)^2 + (∑ x, d x)^2 ∧
      ∀ k, k ≠ 0 →
        (∑ t, (a t * a (t+k) + b t * b (t+k) + c t * c (t+k) + d t * d (t+k))) ≤ 0

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in

theorem main : H1 → H2 → OMA.R_Hadamard_HadamardConjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 p hhi
  by_cases h : p ≤ 150
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h) hhi

end OMA.R_Hadamard_HadamardConjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
