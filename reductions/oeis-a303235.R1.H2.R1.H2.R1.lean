import OMAReductions.R_oeis_a303235_R1_H2_R1

namespace OMA.R_oeis_a303235_R1_H2_R1_H2_R1

/-- Every integer from 351 through 70000 has an ordered representation. -/
def H1 : Prop := ∀ n : ℕ, 350 < n → n ≤ 70000 →
  ∃ x y a b : ℕ, x ≤ y ∧ n = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2

/-- The conjecture for integers beyond 70000. -/
def H2 : Prop := ∀ n : ℕ, 70000 < n →
  ∃ x y a b : ℕ, x ≤ y ∧ n = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2

theorem main : H1 → H2 → OMA.R_oeis_a303235_R1_H2_R1.H2 := by
  intro h1 h2 n hlo _
  exact (le_or_gt n 70000).elim (h1 n hlo) (h2 n)

end OMA.R_oeis_a303235_R1_H2_R1_H2_R1
