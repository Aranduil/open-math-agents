import OMAReductions.R_wpc_mumford_tate_conjecture_R1_H1_R1_H2_R1

-- Reduction wpc-mumford-tate-conjecture.R1.H1.R1.H2.R1.H1.R1 of step wpc-mumford-tate-conjecture.R1.H1.R1.H2.R1.H1
-- Credit: @Gonhog-Creator

/-!
Case split on the matrix argument of the Mumford-Tate closure
propagation for number fields of degree at most two: the leaf
already assumes the identity point 1 lies in the potential
closure of the torsion images, so the M = 1 instance (H1) is
provable immediately, while M != 1 (H2) is the open claim that
closure propagates to every other Mumford-Tate point.
-/

namespace OMA.R_wpc_mumford_tate_conjecture_R1_H1_R1_H2_R1_H1_R1

open AlgebraicGeometry CategoryTheory OMA.S_wpc_mumford_tate_conjecture
open scoped AlgebraicGeometry CategoryTheory.MonObj
open OMA.R_wpc_mumford_tate_conjecture_R1

/-- The identity point: provable from the leaf hypothesis. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    (A : Over (Spec (.of K))) [GrpObj A] [IsProper A.hom] [Smooth A.hom]
    [GeometricallyIntegral A.hom] (ℓ : ℕ) [Fact ℓ.Prime]
    (P : PeriodPresentation K A 1), Module.finrank ℚ K ≤ 2 → inPotentialClosure ℓ (2 * 1)
      (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) 1 →
    isMTPoint (2 * 1) (hodgeMatrix P.periods) ℓ 1 →
    ∀ M : Matrix.GeneralLinearGroup (Fin (2 * 1)) (AlgebraicClosure ℚ_[ℓ]),
      isMTPoint (2 * 1) (hodgeMatrix P.periods) ℓ M → M = 1 →
        inPotentialClosure ℓ (2 * 1)
          (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) M

/-- The open core: closure propagation to non-identity MT points. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    (A : Over (Spec (.of K))) [GrpObj A] [IsProper A.hom] [Smooth A.hom]
    [GeometricallyIntegral A.hom] (ℓ : ℕ) [Fact ℓ.Prime]
    (P : PeriodPresentation K A 1), Module.finrank ℚ K ≤ 2 → inPotentialClosure ℓ (2 * 1)
      (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) 1 →
    isMTPoint (2 * 1) (hodgeMatrix P.periods) ℓ 1 →
    ∀ M : Matrix.GeneralLinearGroup (Fin (2 * 1)) (AlgebraicClosure ℚ_[ℓ]),
      isMTPoint (2 * 1) (hodgeMatrix P.periods) ℓ M → M ≠ 1 →
        inPotentialClosure ℓ (2 * 1)
          (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) M

theorem main : H1 → H2 → OMA.R_wpc_mumford_tate_conjecture_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 K _ _ _ A _ _ _ _ ℓ _ P hfin hpc hmt M hM
  by_cases heq : M = 1
  · exact h1 K A ℓ P hfin hpc hmt M hM heq
  · exact h2 K A ℓ P hfin hpc hmt M hM heq

end OMA.R_wpc_mumford_tate_conjecture_R1_H1_R1_H2_R1_H1_R1
