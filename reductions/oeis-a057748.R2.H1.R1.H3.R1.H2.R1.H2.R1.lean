import OMAReductions.R_oeis_a057748_R2_H1_R1_H3_R1_H2_R1

/-!
Refine H2 at k = 3200.
-/

namespace OMA.R_oeis_a057748_R2_H1_R1_H3_R1_H2_R1_H2_R1

open OMA.S_oeis_a057748

def H1 : Prop :=
  ∀ k : ℕ, 1600 < k → k ≤ 3200 → ∃ p q : ℕ, p + q = 12 * k + 7 ∧ IsTwinLucky p ∧ IsTwinEvenLucky q

def H2 : Prop :=
  ∀ k : ℕ, 3200 < k → ∃ p q : ℕ, p + q = 12 * k + 7 ∧ IsTwinLucky p ∧ IsTwinEvenLucky q

theorem main : H1 → H2 → OMA.R_oeis_a057748_R2_H1_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 3200
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a057748_R2_H1_R1_H3_R1_H2_R1_H2_R1
