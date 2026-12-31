import OMAReductions.R_oeis_a160433_R1_H4_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_oeis_a160433_R1_H4_R1_H1_R1

open OMA.S_oeis_a160433

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → Real.log ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) / 2 < (a n : ℝ)

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → Real.log ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) / 2 < (a n : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a160433_R1_H4_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a160433_R1_H4_R1_H1_R1
