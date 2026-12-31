import OMAReductions.R_oeis_a243957_R2_H2_R1_H2_R1

/-!
Refine H2 at n = 1344.
-/

namespace OMA.R_oeis_a243957_R2_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a243957

def H1 : Prop :=
  ∀ n : ℕ, 672 < n → n ≤ 1344 → n % 6 = 3 → (f n).Prime → ¬ (2 ^ f n - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1344 < n → n % 6 = 3 → (f n).Prime → ¬ (2 ^ f n - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a243957_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1344
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a243957_R2_H2_R1_H2_R1_H2_R1
