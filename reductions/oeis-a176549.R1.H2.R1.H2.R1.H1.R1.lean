import OMAReductions.R_oeis_a176549_R1_H2_R1_H2_R1

/-!
Bisect H1 band (308, 616] at m = 462.
-/

namespace OMA.R_oeis_a176549_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, 308 < m → m ≤ 462 → (m % 4 = 1 ∨ m % 4 = 2) → m % 7 ≠ 3 → m % 19 ≠ 4 → m % 19 ≠ 14 →
    (18 * m ^ 2 + 18 * m + 1).Prime → ¬ (2 ^ (18 * m ^ 2 + 18 * m + 1) - 1).Prime

def H2 : Prop :=
  ∀ m : ℕ, 462 < m → m ≤ 616 → (m % 4 = 1 ∨ m % 4 = 2) → m % 7 ≠ 3 → m % 19 ≠ 4 → m % 19 ≠ 14 →
    (18 * m ^ 2 + 18 * m + 1).Prime → ¬ (2 ^ (18 * m ^ 2 + 18 * m + 1) - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a176549_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 462
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a176549_R1_H2_R1_H2_R1_H1_R1
