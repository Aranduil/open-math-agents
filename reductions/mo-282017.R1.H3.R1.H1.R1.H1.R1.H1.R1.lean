import OMAReductions.R_mo_282017_R1_H3_R1_H1_R1_H1_R1

/-!
Bisect H1 at r = 75.
-/

namespace OMA.R_mo_282017_R1_H3_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ r s : ℕ, r ≤ 75 → s < r → 3 < s →
    OMA.S_mo_282017.R r (s - 1) <
      OMA.S_mo_282017.R r s - OMA.S_mo_282017.R (r - 1) (s - 1)

def H2 : Prop :=
  ∀ r s : ℕ, 75 < r → r ≤ 150 → s < r → 3 < s →
    OMA.S_mo_282017.R r (s - 1) <
      OMA.S_mo_282017.R r s - OMA.S_mo_282017.R (r - 1) (s - 1)

theorem main : H1 → H2 → OMA.R_mo_282017_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 r s hhi
  by_cases h : r ≤ 75
  · exact h1 r s h
  · exact h2 r s (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_282017_R1_H3_R1_H1_R1_H1_R1_H1_R1
