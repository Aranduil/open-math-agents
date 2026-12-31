import OMAReductions.R_oeis_a208884_R1_H2_R2_H3_R1_H2_R1

/-!
Refine H2 at m = 2412.
-/

namespace OMA.R_oeis_a208884_R1_H2_R2_H3_R1_H2_R1_H2_R1

open OMA.S_oeis_a208884

def H1 : Prop :=
  ∀ m : ℕ, 1206 < m → m ≤ 2412 → ¬ Nat.Prime m → m % 4 = 3 →
    ∃ j k : ℕ, 1 ≤ j ∧ 1 ≤ k ∧ OMA.S_oeis_a208884.a (2 * j - 1) + 4 * j + 1 = 2 ^ k * m

def H2 : Prop :=
  ∀ m : ℕ, 2412 < m → ¬ Nat.Prime m → m % 4 = 3 →
    ∃ j k : ℕ, 1 ≤ j ∧ 1 ≤ k ∧ OMA.S_oeis_a208884.a (2 * j - 1) + 4 * j + 1 = 2 ^ k * m

theorem main : H1 → H2 → OMA.R_oeis_a208884_R1_H2_R2_H3_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 2412
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a208884_R1_H2_R2_H3_R1_H2_R1_H2_R1
