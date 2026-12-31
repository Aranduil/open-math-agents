import OMAReductions.R_oeis_a270592_R1_H2_R1_H1_R1

/-!
Bisect H1 at n = 75.
-/

namespace OMA.R_oeis_a270592_R1_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a270592

def H1 : Prop :=
  ∀ n p q : ℕ, n ≤ 75 → Good n p q → (∀ p' q' : ℕ, Good n p' q' → p ≤ p') → prim n ∣ p + 1

def H2 : Prop :=
  ∀ n p q : ℕ, 75 < n → n ≤ 150 → Good n p q → (∀ p' q' : ℕ, Good n p' q' → p ≤ p') → prim n ∣ p + 1

theorem main : H1 → H2 → OMA.R_oeis_a270592_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n p q hhi
  by_cases h : n ≤ 75
  · exact h1 n p q h
  · exact h2 n p q (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a270592_R1_H2_R1_H1_R1_H1_R1
