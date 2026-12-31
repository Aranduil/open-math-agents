import OMAReductions.R_oeis_a234308_R1_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1360.
-/

namespace OMA.R_oeis_a234308_R1_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a234308

def H1 : Prop :=
  ∀ n : ℕ, 680 < n → n ≤ 1360 → ∃ k : ℕ, 0 < k ∧ 2 * k ≤ n ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (n - k) - 1)

def H2 : Prop :=
  ∀ n : ℕ, 1360 < n → ∃ k : ℕ, 0 < k ∧ 2 * k ≤ n ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (n - k) - 1)

theorem main : H1 → H2 → OMA.R_oeis_a234308_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1360
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a234308_R1_H1_R1_H2_R1_H2_R1_H2_R1
