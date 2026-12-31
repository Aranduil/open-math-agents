import OMAReductions.R_oeis_a350877_R1_H2_R1_H1_R1

/-!
Bisect H1 at m = 75.
-/

namespace OMA.R_oeis_a350877_R1_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a350877

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 75 → Odd m → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ sisyphus n = m

def H2 : Prop :=
  ∀ m : ℕ, 75 < m → m ≤ 150 → Odd m → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ sisyphus n = m

theorem main : H1 → H2 → OMA.R_oeis_a350877_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 m hhi
  by_cases h : m ≤ 75
  · exact h1 m h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a350877_R1_H2_R1_H1_R1_H1_R1
