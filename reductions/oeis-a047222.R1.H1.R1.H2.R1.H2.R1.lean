import OMAReductions.R_oeis_a047222_R1_H1_R1_H2_R1

/-!
Refine H2 at m = 1200.
-/

namespace OMA.R_oeis_a047222_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 600 < m → m ≤ 1200 → ¬ IsSquare (6 * m) → m % 5 = 0 →
    Set.Infinite {p : ℕ | Nat.Prime p ∧ 6 * m < p ^ 2 ∧
      Nat.Prime (p ^ 2 - 6 * m) ∧ Nat.Prime (p ^ 2 + 6 * m)}

def H2 : Prop :=
  ∀ m : ℕ, 1200 < m → ¬ IsSquare (6 * m) → m % 5 = 0 →
    Set.Infinite {p : ℕ | Nat.Prime p ∧ 6 * m < p ^ 2 ∧
      Nat.Prime (p ^ 2 - 6 * m) ∧ Nat.Prime (p ^ 2 + 6 * m)}

theorem main : H1 → H2 → OMA.R_oeis_a047222_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 1200
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a047222_R1_H1_R1_H2_R1_H2_R1
