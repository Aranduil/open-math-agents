import OMAReductions.R_mo_438294_R1_H2_R1

/-!
Refine H2 at d = 606.
-/

namespace OMA.R_mo_438294_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ d : ℕ, 303 < d → d ≤ 606 → Squarefree d → (d % 4 = 1 ∨ d % 4 = 3) →
    AlgebraicIndependent ℚ
      ![(Real.pi : ℂ), Complex.exp ((Real.pi : ℂ) * Complex.I * (Real.sqrt d : ℂ))]

def H2 : Prop :=
  ∀ d : ℕ, 606 < d → Squarefree d → (d % 4 = 1 ∨ d % 4 = 3) →
    AlgebraicIndependent ℚ
      ![(Real.pi : ℂ), Complex.exp ((Real.pi : ℂ) * Complex.I * (Real.sqrt d : ℂ))]

theorem main : H1 → H2 → OMA.R_mo_438294_R1_H2_R1.H2 := by
  intro h1 h2 d hlo
  by_cases h : d ≤ 606
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h)

end OMA.R_mo_438294_R1_H2_R1_H2_R1
