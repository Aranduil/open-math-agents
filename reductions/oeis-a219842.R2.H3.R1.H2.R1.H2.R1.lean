import OMAReductions.R_oeis_a219842_R2_H3_R1_H2_R1

/-!
Refine H2 at n = 400004000.
-/

namespace OMA.R_oeis_a219842_R2_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 200002000 < n → n ≤ 400004000 → ¬ 3 ∣ n →
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3 * a + b ∧ (6 * a * b + 1).Prime ∧
      (6 * a * b - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 400004000 < n → ¬ 3 ∣ n →
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3 * a + b ∧ (6 * a * b + 1).Prime ∧
      (6 * a * b - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a219842_R2_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 400004000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a219842_R2_H3_R1_H2_R1_H2_R1
