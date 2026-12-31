import OMAReductions.R_mo_282017_R1_H3_R1_H1_R1_H2_R1

/-!
Refine H2 at r = 1200.
-/

namespace OMA.R_mo_282017_R1_H3_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ r s : ℕ, 600 < r → r ≤ 1200 → s < r → 3 < s →
    OMA.S_mo_282017.R r (s - 1) <
      OMA.S_mo_282017.R r s - OMA.S_mo_282017.R (r - 1) (s - 1)

def H2 : Prop :=
  ∀ r s : ℕ, 1200 < r → s < r → 3 < s →
    OMA.S_mo_282017.R r (s - 1) <
      OMA.S_mo_282017.R r s - OMA.S_mo_282017.R (r - 1) (s - 1)

theorem main : H1 → H2 → OMA.R_mo_282017_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 r s hlo
  by_cases h : r ≤ 1200
  · exact h1 r s hlo h
  · exact h2 r s (Nat.lt_of_not_ge h)

end OMA.R_mo_282017_R1_H3_R1_H1_R1_H2_R1_H2_R1
