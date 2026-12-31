import OMAReductions.R_oeis_a219842_R2

/-!
Split H2 at k = 300.
-/

namespace OMA.R_oeis_a219842_R2_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → 100000000 < 3 * k →
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ k = a + b ∧ (18 * a * b + 1).Prime ∧
      (18 * a * b - 1).Prime

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → 100000000 < 3 * k →
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ k = a + b ∧ (18 * a * b + 1).Prime ∧
      (18 * a * b - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a219842_R2.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_oeis_a219842_R2_H2_R1
