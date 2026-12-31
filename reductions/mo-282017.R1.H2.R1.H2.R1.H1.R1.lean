import OMAReductions.R_mo_282017_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at r = 450.
-/

namespace OMA.R_mo_282017_R1_H2_R1_H2_R1_H1_R1

open OMA.S_mo_282017

def H1 : Prop :=
  ∀ r s : ℕ, 300 < r → r ≤ 450 → 2 ≤ r → 2 ≤ s →
    R (r - 1) s + R r (s - 1) ≤ 2 * (R r s - R (r - 1) (s - 1))

def H2 : Prop :=
  ∀ r s : ℕ, 450 < r → r ≤ 600 → 2 ≤ r → 2 ≤ s →
    R (r - 1) s + R r (s - 1) ≤ 2 * (R r s - R (r - 1) (s - 1))

theorem main : H1 → H2 → OMA.R_mo_282017_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 r s hlo hhi
  by_cases h : r ≤ 450
  · exact h1 r s hlo h
  · exact h2 r s (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_282017_R1_H2_R1_H2_R1_H1_R1
