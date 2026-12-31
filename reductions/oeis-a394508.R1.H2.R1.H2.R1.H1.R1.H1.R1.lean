import OMAReductions.R_oeis_a394508_R1_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 band (1, 50] at n = 25.
-/

namespace OMA.R_oeis_a394508_R1_H2_R1_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a394508

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 25 → Odd n → ¬ (a n).Prime

def H2 : Prop :=
  ∀ n : ℕ, 25 < n → n ≤ 50 → Odd n → ¬ (a n).Prime

theorem main : H1 → H2 → OMA.R_oeis_a394508_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 25
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a394508_R1_H2_R1_H2_R1_H1_R1_H1_R1
