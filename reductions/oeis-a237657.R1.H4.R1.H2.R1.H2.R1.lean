import OMAReductions.R_oeis_a237657_R1_H4_R1_H2_R1

/-!
Refine H2 at n = 1280.
-/

namespace OMA.R_oeis_a237657_R1_H4_R1_H2_R1_H2_R1

open OMA.S_oeis_a237657

def H1 : Prop :=
  ∀ n : ℕ, 640 < n → n ≤ 1280 → ∃ p, p.Prime ∧ n < p ∧ p < 2 * n ∧ (Nat.primeCounting (p ^ 2)).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1280 < n → ∃ p, p.Prime ∧ n < p ∧ p < 2 * n ∧ (Nat.primeCounting (p ^ 2)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a237657_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1280
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a237657_R1_H4_R1_H2_R1_H2_R1
