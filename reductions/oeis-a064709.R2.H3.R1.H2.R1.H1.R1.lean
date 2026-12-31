import OMAReductions.R_oeis_a064709_R2_H3_R1_H2_R1

/-!
Bisect H1 band (300, 600] at a = 450.
-/

namespace OMA.R_oeis_a064709_R2_H3_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ a b : ℕ, 300 < a → a ≤ 450 → a % 12 = b % 12 → (a % 12 = 1 ∨ a % 12 = 7) →
    2304 < 2^a * 3^b → ∃ i : ℕ, i < 9 ∧ (2^a * 3^b - 5 + i).primeFactors.card ≠ 2

def H2 : Prop :=
  ∀ a b : ℕ, 450 < a → a ≤ 600 → a % 12 = b % 12 → (a % 12 = 1 ∨ a % 12 = 7) →
    2304 < 2^a * 3^b → ∃ i : ℕ, i < 9 ∧ (2^a * 3^b - 5 + i).primeFactors.card ≠ 2

theorem main : H1 → H2 → OMA.R_oeis_a064709_R2_H3_R1_H2_R1.H1 := by
  intro h1 h2 a b hlo hhi
  by_cases h : a ≤ 450
  · exact h1 a b hlo h
  · exact h2 a b (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a064709_R2_H3_R1_H2_R1_H1_R1
