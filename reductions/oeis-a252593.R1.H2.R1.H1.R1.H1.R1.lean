import OMAReductions.R_oeis_a252593_R1_H2_R1_H1_R1

/-!
Bisect H1 at d = 75.
-/

namespace OMA.R_oeis_a252593_R1_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a252593

def H1 : Prop :=
  ∀ d : ℕ, d ≤ 75 → d < 477 → ∀ (c : ℕ → ℚ) (N : ℕ), ∃ n : ℕ, N ≤ n ∧ d ≤ n ∧
    (a n : ℚ) ≠ ∑ i ∈ Finset.Icc 1 d, c i * (a (n - i) : ℚ)

def H2 : Prop :=
  ∀ d : ℕ, 75 < d → d ≤ 150 → d < 477 → ∀ (c : ℕ → ℚ) (N : ℕ), ∃ n : ℕ, N ≤ n ∧ d ≤ n ∧
    (a n : ℚ) ≠ ∑ i ∈ Finset.Icc 1 d, c i * (a (n - i) : ℚ)

theorem main : H1 → H2 → OMA.R_oeis_a252593_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 d hhi
  by_cases h : d ≤ 75
  · exact h1 d h
  · exact h2 d (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a252593_R1_H2_R1_H1_R1_H1_R1
