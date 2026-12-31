import OMAReductions.R_oeis_a179383_R1_H2_R1_H1_R1

/-!
Bisect H1 at p = 75.
-/

namespace OMA.R_oeis_a179383_R1_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a179383 Finset Function

def H1 : Prop :=
  ∀ p k : ℕ, p ≤ 75 → p.Prime → Odd p → 3 ≤ k →
    orderOf (2 : ZMod (p^k)) = (p^k).totient →
    ∃ q : ℕ, q.Prime ∧ orderOf (2 : ZMod q) = q-1 ∧ (p^k).totient < q ∧ q < p^k

def H2 : Prop :=
  ∀ p k : ℕ, 75 < p → p ≤ 150 → p.Prime → Odd p → 3 ≤ k →
    orderOf (2 : ZMod (p^k)) = (p^k).totient →
    ∃ q : ℕ, q.Prime ∧ orderOf (2 : ZMod q) = q-1 ∧ (p^k).totient < q ∧ q < p^k

theorem main : H1 → H2 → OMA.R_oeis_a179383_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 p k hhi
  by_cases h : p ≤ 75
  · exact h1 p k h
  · exact h2 p k (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a179383_R1_H2_R1_H1_R1_H1_R1
