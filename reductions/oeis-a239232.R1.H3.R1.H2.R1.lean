import OMAReductions.R_oeis_a239232_R1_H3_R1

/-!
Refine H2 at n = 676.
-/

namespace OMA.R_oeis_a239232_R1_H3_R1_H2_R1

open OMA.S_oeis_a239232

def H1 : Prop :=
  ∀ n : ℕ, 338 < n → n ≤ 676 → ∃ k, 1 ≤ k ∧ k ≤ n ∧ (p (n + k)).Prime

def H2 : Prop :=
  ∀ n : ℕ, 676 < n → ∃ k, 1 ≤ k ∧ k ≤ n ∧ (p (n + k)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a239232_R1_H3_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 676
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a239232_R1_H3_R1_H2_R1
