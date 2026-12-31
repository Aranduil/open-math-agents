import OMAReductions.R_oeis_a079629_R2_H2_R1

/-!
Refine H2 at p = 4046.
-/

namespace OMA.R_oeis_a079629_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 2023 < p → p ≤ 4046 → p.Prime → (p + 2).Prime → p % 4 = 3 →
    ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ p ^ 2 < r ∧ r + 2 < (p + 2) ^ 2

def H2 : Prop :=
  ∀ p : ℕ, 4046 < p → p.Prime → (p + 2).Prime → p % 4 = 3 →
    ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ p ^ 2 < r ∧ r + 2 < (p + 2) ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a079629_R2_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 4046
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a079629_R2_H2_R1_H2_R1
