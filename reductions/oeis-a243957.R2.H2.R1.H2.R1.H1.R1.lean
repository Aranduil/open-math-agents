import OMAReductions.R_oeis_a243957_R2_H2_R1_H2_R1

/-!
Bisect H1 band (336, 672] at n = 504.
-/

namespace OMA.R_oeis_a243957_R2_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a243957

def H1 : Prop :=
  ∀ n : ℕ, 336 < n → n ≤ 504 → n % 6 = 3 → (f n).Prime → ¬ (2 ^ f n - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 504 < n → n ≤ 672 → n % 6 = 3 → (f n).Prime → ¬ (2 ^ f n - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a243957_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 504
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a243957_R2_H2_R1_H2_R1_H1_R1
