import OMAReductions.R_oeis_a350877_R1_H2_R1_H1_R1

/-!
Refine H2 at m = 300.
-/

namespace OMA.R_oeis_a350877_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a350877

def H1 : Prop :=
  ∀ m : ℕ, 150 < m → m ≤ 300 → m ≤ 300 → Odd m → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ sisyphus n = m

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → m ≤ 300 → Odd m → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ sisyphus n = m

theorem main : H1 → H2 → OMA.R_oeis_a350877_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 300
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a350877_R1_H2_R1_H1_R1_H2_R1
