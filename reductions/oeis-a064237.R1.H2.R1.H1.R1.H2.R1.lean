import OMAReductions.R_oeis_a064237_R1_H2_R1_H1_R1

/-!
Refine H2 at B = 300.
-/

namespace OMA.R_oeis_a064237_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ B : ℕ, 150 < B → B ≤ 300 → B ≤ 300 → ∃ m : ℕ, B < m ∧ 2 ≤ m ∧ (m + m + 1).Prime ∧
    ((m + m + 1 : ℕ) : ℤ) ^ 2 ∣
      (-1 : ℤ) ^ m * (4 ^ m * (m.factorial : ℤ)) ^ 2 + 1

def H2 : Prop :=
  ∀ B : ℕ, 300 < B → B ≤ 300 → ∃ m : ℕ, B < m ∧ 2 ≤ m ∧ (m + m + 1).Prime ∧
    ((m + m + 1 : ℕ) : ℤ) ^ 2 ∣
      (-1 : ℤ) ^ m * (4 ^ m * (m.factorial : ℤ)) ^ 2 + 1

theorem main : H1 → H2 → OMA.R_oeis_a064237_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 B hlo
  by_cases h : B ≤ 300
  · exact h1 B hlo h
  · exact h2 B (Nat.lt_of_not_ge h)

end OMA.R_oeis_a064237_R1_H2_R1_H1_R1_H2_R1
