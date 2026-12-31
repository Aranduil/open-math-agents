import OMAReductions.R_oeis_a231557_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at m = 1860.
-/

namespace OMA.R_oeis_a231557_R1_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 930 < m → m ≤ 1860 → m % 2 = 1 → ¬ m.Prime → ¬ (m + 4).Prime →
    ∃ j : ℕ, 2 ≤ j ∧ 2 * j + 2 < m ∧
      (m + 2 * (4 ^ j - (j + 1))).Prime

def H2 : Prop :=
  ∀ m : ℕ, 1860 < m → m % 2 = 1 → ¬ m.Prime → ¬ (m + 4).Prime →
    ∃ j : ℕ, 2 ≤ j ∧ 2 * j + 2 < m ∧
      (m + 2 * (4 ^ j - (j + 1))).Prime

theorem main : H1 → H2 → OMA.R_oeis_a231557_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 1860
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a231557_R1_H2_R1_H1_R1_H2_R1_H2_R1
