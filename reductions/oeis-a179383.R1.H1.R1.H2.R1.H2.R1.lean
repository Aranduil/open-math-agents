import OMAReductions.R_oeis_a179383_R1_H1_R1_H2_R1

/-!
Refine H2 at d = 1220.
-/

namespace OMA.R_oeis_a179383_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a179383 Finset Function

def H1 : Prop :=
  ∀ d : ℕ, 610 < d → d ≤ 1220 → Odd d → ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧
    orderOf (2 : ZMod q) = q-1 ∧ d.totient/2 + d/4 ≤ q ∧ q ≤ d

def H2 : Prop :=
  ∀ d : ℕ, 1220 < d → Odd d → ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧
    orderOf (2 : ZMod q) = q-1 ∧ d.totient/2 + d/4 ≤ q ∧ q ≤ d

theorem main : H1 → H2 → OMA.R_oeis_a179383_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 d hlo
  by_cases h : d ≤ 1220
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h)

end OMA.R_oeis_a179383_R1_H1_R1_H2_R1_H2_R1
