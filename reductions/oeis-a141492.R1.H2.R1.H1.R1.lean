import OMAReductions.R_oeis_a141492_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_oeis_a141492_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → 1 ≤ n → ∀ k : ℤ,
    0 < ((n : ℝ) / (10 : ℝ) ^ n) * (2 * (k : ℝ) + 1) - 2 / Real.log 10 →
    Real.log 10 / 6 * ((n : ℝ) / (10 : ℝ) ^ n) ^ 2 ≤
      ((n : ℝ) / (10 : ℝ) ^ n) * (2 * (k : ℝ) + 1) - 2 / Real.log 10

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → 1 ≤ n → ∀ k : ℤ,
    0 < ((n : ℝ) / (10 : ℝ) ^ n) * (2 * (k : ℝ) + 1) - 2 / Real.log 10 →
    Real.log 10 / 6 * ((n : ℝ) / (10 : ℝ) ^ n) ^ 2 ≤
      ((n : ℝ) / (10 : ℝ) ^ n) * (2 * (k : ℝ) + 1) - 2 / Real.log 10

theorem main : H1 → H2 → OMA.R_oeis_a141492_R1_H2_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a141492_R1_H2_R1_H1_R1
