import OMAReductions.R_oeis_a047222_R1_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at m = 450.
-/

namespace OMA.R_oeis_a047222_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, 300 < m → m ≤ 450 → ¬ IsSquare (6 * m) → m % 5 = 0 →
    Set.Infinite {p : ℕ | Nat.Prime p ∧ 6 * m < p ^ 2 ∧
      Nat.Prime (p ^ 2 - 6 * m) ∧ Nat.Prime (p ^ 2 + 6 * m)}

def H2 : Prop :=
  ∀ m : ℕ, 450 < m → m ≤ 600 → ¬ IsSquare (6 * m) → m % 5 = 0 →
    Set.Infinite {p : ℕ | Nat.Prime p ∧ 6 * m < p ^ 2 ∧
      Nat.Prime (p ^ 2 - 6 * m) ∧ Nat.Prime (p ^ 2 + 6 * m)}

theorem main : H1 → H2 → OMA.R_oeis_a047222_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 450
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a047222_R1_H1_R1_H2_R1_H1_R1
