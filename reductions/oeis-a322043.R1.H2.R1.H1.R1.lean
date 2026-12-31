import OMAReductions.R_oeis_a322043_R1_H2_R1

/-!
Bisect H1 band (53, 353] at k = 203.
-/

namespace OMA.R_oeis_a322043_R1_H2_R1_H1_R1

open OMA.S_oeis_a322043
open PowerSeries

def H1 : Prop :=
  ∀ k : ℕ, 53 < k → k ≤ 203 → OMA.S_oeis_a322043.Z k → ∃ m : ℕ, k = 53 + 429 * m * (m + 1) / 2

def H2 : Prop :=
  ∀ k : ℕ, 203 < k → k ≤ 353 → OMA.S_oeis_a322043.Z k → ∃ m : ℕ, k = 53 + 429 * m * (m + 1) / 2

theorem main : H1 → H2 → OMA.R_oeis_a322043_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 203
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a322043_R1_H2_R1_H1_R1
