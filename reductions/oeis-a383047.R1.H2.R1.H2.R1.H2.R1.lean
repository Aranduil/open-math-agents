import OMAReductions.R_oeis_a383047_R1_H2_R1_H2_R1

/-!
Refine H2 at d = 1208.
-/

namespace OMA.R_oeis_a383047_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ d : ℕ, 604 < d → d ≤ 1208 → Squarefree d →
    OMA.S_oeis_a383047.CountsAgree d →
      ∃ X Y : OMA.S_oeis_a383047.quadraticField d, Y ^ 2 = X ^ 3 - 432 ∧ X ≠ 12

def H2 : Prop :=
  ∀ d : ℕ, 1208 < d → Squarefree d →
    OMA.S_oeis_a383047.CountsAgree d →
      ∃ X Y : OMA.S_oeis_a383047.quadraticField d, Y ^ 2 = X ^ 3 - 432 ∧ X ≠ 12

theorem main : H1 → H2 → OMA.R_oeis_a383047_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 d hlo
  by_cases h : d ≤ 1208
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h)

end OMA.R_oeis_a383047_R1_H2_R1_H2_R1_H2_R1
