import OMAReductions.R_oeis_a383047_R1_H2_R1_H2_R1

/-!
Bisect H1 band (302, 604] at d = 453.
-/

namespace OMA.R_oeis_a383047_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ d : ℕ, 302 < d → d ≤ 453 → Squarefree d →
    OMA.S_oeis_a383047.CountsAgree d →
      ∃ X Y : OMA.S_oeis_a383047.quadraticField d, Y ^ 2 = X ^ 3 - 432 ∧ X ≠ 12

def H2 : Prop :=
  ∀ d : ℕ, 453 < d → d ≤ 604 → Squarefree d →
    OMA.S_oeis_a383047.CountsAgree d →
      ∃ X Y : OMA.S_oeis_a383047.quadraticField d, Y ^ 2 = X ^ 3 - 432 ∧ X ≠ 12

theorem main : H1 → H2 → OMA.R_oeis_a383047_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 d hlo hhi
  by_cases h : d ≤ 453
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a383047_R1_H2_R1_H2_R1_H1_R1
