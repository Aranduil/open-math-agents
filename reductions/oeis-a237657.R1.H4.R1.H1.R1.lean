import OMAReductions.R_oeis_a237657_R1_H4_R1

/-!
Bisect H1 band (20, 320] at n = 170.
-/

namespace OMA.R_oeis_a237657_R1_H4_R1_H1_R1

open OMA.S_oeis_a237657

def H1 : Prop :=
  ∀ n : ℕ, 20 < n → n ≤ 170 → ∃ p, p.Prime ∧ n < p ∧ p < 2 * n ∧ (Nat.primeCounting (p ^ 2)).Prime

def H2 : Prop :=
  ∀ n : ℕ, 170 < n → n ≤ 320 → ∃ p, p.Prime ∧ n < p ∧ p < 2 * n ∧ (Nat.primeCounting (p ^ 2)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a237657_R1_H4_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 170
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a237657_R1_H4_R1_H1_R1
