import OMAReductions.R_oeis_a217721_R1

namespace OMA.R_oeis_a217721_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 3000 < n → n ≤ 3020 →
    ∃ p : ℕ, p.Prime ∧ (n : ℝ) ^ 2 - Real.logb 2 n ^ 2 ≤ p ∧ p ≤ n ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 3020 < n →
    ∃ p : ℕ, p.Prime ∧ (n : ℝ) ^ 2 - Real.logb 2 n ^ 2 ≤ p ∧ p ≤ n ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a217721_R1.H2 := by
  intro h1 h2 n hgt
  by_cases hle : n ≤ 3020
  · exact h1 n hgt hle
  · exact h2 n (by omega)

end OMA.R_oeis_a217721_R1_H2_R1
