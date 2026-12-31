import OMAReductions.R_oeis_a300666_R1_H2_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a300666_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → ¬ 16 ∣ n → n ≠ 3 → (¬ ∃ z w : ℕ, n = z ^ 2 + w ^ 2) →
    (∀ t : ℕ, 1 < t → ¬ t ^ 4 ∣ n) →
    ∃ r : ℕ, (∀ p ∈ r.primeFactors, p % 4 = 3 → Even (padicValNat p r)) ∧
      ((∃ a b : ℕ, b ^ 2 ≤ 3 * a ^ 2 ∧
          a ^ 4 + (3 * a ^ 2 - b ^ 2) ^ 2 + r = n) ∨
       (∃ a b : ℕ, 3 ∣ b ^ 2 + 2 * a ^ 2 ∧
          ((b ^ 2 + 2 * a ^ 2) / 3) ^ 2 + 4 * a ^ 4 + r = n))

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ¬ 16 ∣ n → n ≠ 3 → (¬ ∃ z w : ℕ, n = z ^ 2 + w ^ 2) →
    (∀ t : ℕ, 1 < t → ¬ t ^ 4 ∣ n) →
    ∃ r : ℕ, (∀ p ∈ r.primeFactors, p % 4 = 3 → Even (padicValNat p r)) ∧
      ((∃ a b : ℕ, b ^ 2 ≤ 3 * a ^ 2 ∧
          a ^ 4 + (3 * a ^ 2 - b ^ 2) ^ 2 + r = n) ∨
       (∃ a b : ℕ, 3 ∣ b ^ 2 + 2 * a ^ 2 ∧
          ((b ^ 2 + 2 * a ^ 2) / 3) ^ 2 + 4 * a ^ 4 + r = n))

theorem main : H1 → H2 → OMA.R_oeis_a300666_R1_H2_R1.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a300666_R1_H2_R1_H1_R1
