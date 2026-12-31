import OMAReductions.R_oeis_a375345_R1_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_oeis_a375345_R1_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a375345

def H1 : Prop :=
  ∀ n m : ℕ, 600 < n → n ≤ 1200 → 2 ≤ n → m ≤ n - 1 → b n m < 3 * n

def H2 : Prop :=
  ∀ n m : ℕ, 1200 < n → 2 ≤ n → m ≤ n - 1 → b n m < 3 * n

theorem main : H1 → H2 → OMA.R_oeis_a375345_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n m hlo
  by_cases h : n ≤ 1200
  · exact h1 n m hlo h
  · exact h2 n m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a375345_R1_H1_R1_H2_R1_H2_R1_H2_R1
