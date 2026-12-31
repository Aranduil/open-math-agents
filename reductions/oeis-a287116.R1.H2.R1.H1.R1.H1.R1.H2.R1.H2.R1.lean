import OMAReductions.R_oeis_a287116_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_oeis_a287116_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a287116

def H1 : Prop :=
  ∀ n : ℕ, 600 < n → n ≤ 1200 → n % 32 = 1 → ¬ IsSquare n → n ≠ 4545 →
    (∀ a q : ℕ, 0 < a → a ≤ 100 → q ∣ n + a → ¬ 4 * a ∣ q + 1) →
    (∀ a k q : ℕ, 0 < a → 0 < k → a * k ≤ 100 → q ∣ n + 4 * a * a * k → ¬ 4 * a * k ∣ q + 1) →
    Rep n

def H2 : Prop :=
  ∀ n : ℕ, 1200 < n → n % 32 = 1 → ¬ IsSquare n → n ≠ 4545 →
    (∀ a q : ℕ, 0 < a → a ≤ 100 → q ∣ n + a → ¬ 4 * a ∣ q + 1) →
    (∀ a k q : ℕ, 0 < a → 0 < k → a * k ≤ 100 → q ∣ n + 4 * a * a * k → ¬ 4 * a * k ∣ q + 1) →
    Rep n

theorem main : H1 → H2 → OMA.R_oeis_a287116_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a287116_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
