import OMAReductions.R_oeis_a047222_R1_H2_R1

/-!
Bisect H1 band (0, 300] at m = 150.
-/

namespace OMA.R_oeis_a047222_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 150 → ¬ IsSquare (6 * m) → (m % 5 = 2 ∨ m % 5 = 3) →
    Set.Infinite {p : ℕ | Nat.Prime p ∧ 6 * m < p ^ 2 ∧
      Nat.Prime (p ^ 2 - 6 * m) ∧ Nat.Prime (p ^ 2 + 6 * m)}

def H2 : Prop :=
  ∀ m : ℕ, 150 < m → m ≤ 300 → ¬ IsSquare (6 * m) → (m % 5 = 2 ∨ m % 5 = 3) →
    Set.Infinite {p : ℕ | Nat.Prime p ∧ 6 * m < p ^ 2 ∧
      Nat.Prime (p ^ 2 - 6 * m) ∧ Nat.Prime (p ^ 2 + 6 * m)}

theorem main : H1 → H2 → OMA.R_oeis_a047222_R1_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 150
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a047222_R1_H2_R1_H1_R1
