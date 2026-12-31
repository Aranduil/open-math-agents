import OMAReductions.R_oeis_a219842_R2_H3_R1

/-!
Bisect H1 band (100000000, 100001000] at n = 100000500.
-/

namespace OMA.R_oeis_a219842_R2_H3_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 100000000 < n → n ≤ 100000500 → ¬ 3 ∣ n →
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3 * a + b ∧ (6 * a * b + 1).Prime ∧
      (6 * a * b - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 100000500 < n → n ≤ 100001000 → ¬ 3 ∣ n →
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3 * a + b ∧ (6 * a * b + 1).Prime ∧
      (6 * a * b - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a219842_R2_H3_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 100000500
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a219842_R2_H3_R1_H1_R1
