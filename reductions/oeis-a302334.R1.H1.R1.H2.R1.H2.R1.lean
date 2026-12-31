import OMAReductions.R_oeis_a302334_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 1204.
-/

namespace OMA.R_oeis_a302334_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 602 < n → n ≤ 1204 → -2 ≤ (OMA.S_oeis_a302334.a (n + 2) : ℤ) - 2 * (OMA.S_oeis_a302334.a (n + 1) : ℤ) + (OMA.S_oeis_a302334.a n : ℤ)

def H2 : Prop :=
  ∀ n : ℕ, 1204 < n → -2 ≤ (OMA.S_oeis_a302334.a (n + 2) : ℤ) - 2 * (OMA.S_oeis_a302334.a (n + 1) : ℤ) + (OMA.S_oeis_a302334.a n : ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a302334_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1204
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a302334_R1_H1_R1_H2_R1_H2_R1
