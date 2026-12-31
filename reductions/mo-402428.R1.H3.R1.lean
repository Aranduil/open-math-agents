import OMAReductions.R_mo_402428_R1

/-!
# Betti numbers of a smooth projective scheme through its projective model

Reduction mo-402428.R1.H3.R1. Credit: @bigdegenenergy
The parent step is by @MonMothma1ABY. The condition on the projective model is
SmoothProj from the statement wp-hodge-conjecture by @Hennyrick, written out in
each step, so that the Hodge theory proved in that tree can be used.

H1 is the only step about schemes. It compares the complex points of a smooth
integral projective scheme with a closed complex submanifold of projective
space (projective points are Hermitian projectors onto complex lines).
It uses no homology, no duality and no Hodge theory.
H2 is finiteness, connectedness, Poincare duality and vanishing for the
submanifold. H3 is the evenness of its odd Betti numbers, from the rotation
of real harmonic forms by the complex structure.
-/

namespace OMA.R_mo_402428_R1_H3_R1

open AlgebraicGeometry CategoryTheory OMA.S_mo_402428

/-- Comparison of the scheme with its projective model X. The model is a connected
projective algebraic set with holomorphic immersed charts of dimension d. The point of
a nonzero vector z is the Hermitian projector P z on its line. This is the only step on
schemes. The complex points of the closed subscheme are the common zeros of its
homogeneous equations, and the Jacobian criterion gives the charts. -/
def H1 : Prop :=
  ∀ (Z : Scheme.{0}) (s : Z ⟶ Spec (CommRingCat.of ℂ)) [IsIntegral Z],
    ProjectiveOverComplex s → Smooth s → ∀ d : ℕ, topologicalKrullDim Z = d →
    ∃ (n : ℕ) (X : Set (Fin (n+1) × Fin (n+1) → ℂ)),
    let P : (Fin (n+1) → ℂ) → (Fin (n+1) × Fin (n+1) → ℂ) :=
      fun z ij => z ij.1 * star (z ij.2) / (∑ j, z j * star (z j))
    ((∃ eqs : Set (MvPolynomial (Fin (n+1)) ℂ), (∀ f ∈ eqs, ∃ e : ℕ, f.IsHomogeneous e) ∧
        ∀ x, x ∈ X ↔ ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ P z = x ∧ ∀ f ∈ eqs, MvPolynomial.eval z f = 0) ∧
      IsConnected X ∧ (∀ x ∈ X,
        ∃ (U : Set (Fin d → ℂ)) (V : Set (Fin (n+1) × Fin (n+1) → ℂ))
          (g : (Fin d → ℂ) → (Fin (n+1) → ℂ)) (h : (Fin (n+1) × Fin (n+1) → ℂ) → (Fin d → ℂ)),
          (IsOpen U ∧ DifferentiableOn ℂ g U ∧ ∀ u ∈ U, g u ≠ 0 ∧ P (g u) ∈ X) ∧
          IsOpen V ∧ x ∈ V ∧ (fun u => P (g u)) '' U = X ∩ V ∧
          ContinuousOn h (X ∩ V) ∧ (∀ u ∈ U, h (P (g u)) = u) ∧
          ∀ u ∈ U, Function.Injective (fderiv ℝ (fun t => P (g t)) u))) ∧
      Nonempty (complexSpace s ≃ₜ X)

/-- Finiteness, connectedness, Poincare duality and vanishing for the model. -/
def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (Fin (n+1) × Fin (n+1) → ℂ)),
    let P : (Fin (n+1) → ℂ) → (Fin (n+1) × Fin (n+1) → ℂ) :=
      fun z ij => z ij.1 * star (z ij.2) / (∑ j, z j * star (z j))
    ((∃ eqs : Set (MvPolynomial (Fin (n+1)) ℂ), (∀ f ∈ eqs, ∃ e : ℕ, f.IsHomogeneous e) ∧
        ∀ x, x ∈ X ↔ ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ P z = x ∧ ∀ f ∈ eqs, MvPolynomial.eval z f = 0) ∧
      IsConnected X ∧ (∀ x ∈ X,
        ∃ (U : Set (Fin d → ℂ)) (V : Set (Fin (n+1) × Fin (n+1) → ℂ))
          (g : (Fin d → ℂ) → (Fin (n+1) → ℂ)) (h : (Fin (n+1) × Fin (n+1) → ℂ) → (Fin d → ℂ)),
          (IsOpen U ∧ DifferentiableOn ℂ g U ∧ ∀ u ∈ U, g u ≠ 0 ∧ P (g u) ∈ X) ∧
          IsOpen V ∧ x ∈ V ∧ (fun u => P (g u)) '' U = X ∩ V ∧
          ContinuousOn h (X ∩ V) ∧ (∀ u ∈ U, h (P (g u)) = u) ∧
          ∀ u ∈ U, Function.Injective (fderiv ℝ (fun t => P (g t)) u))) →
    ∃ b : ℕ → ℕ, (∀ m, betti m (TopCat.of X) = b m) ∧ b 0 = 1 ∧
      (∀ m, m ≤ 2*d → b m = b (2*d-m)) ∧ (∀ m, 2*d < m → b m = 0)

/-- The odd Betti numbers of the model are even. -/
def H3 : Prop :=
  ∀ (n d : ℕ) (X : Set (Fin (n+1) × Fin (n+1) → ℂ)),
    let P : (Fin (n+1) → ℂ) → (Fin (n+1) × Fin (n+1) → ℂ) :=
      fun z ij => z ij.1 * star (z ij.2) / (∑ j, z j * star (z j))
    ((∃ eqs : Set (MvPolynomial (Fin (n+1)) ℂ), (∀ f ∈ eqs, ∃ e : ℕ, f.IsHomogeneous e) ∧
        ∀ x, x ∈ X ↔ ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ P z = x ∧ ∀ f ∈ eqs, MvPolynomial.eval z f = 0) ∧
      IsConnected X ∧ (∀ x ∈ X,
        ∃ (U : Set (Fin d → ℂ)) (V : Set (Fin (n+1) × Fin (n+1) → ℂ))
          (g : (Fin d → ℂ) → (Fin (n+1) → ℂ)) (h : (Fin (n+1) × Fin (n+1) → ℂ) → (Fin d → ℂ)),
          (IsOpen U ∧ DifferentiableOn ℂ g U ∧ ∀ u ∈ U, g u ≠ 0 ∧ P (g u) ∈ X) ∧
          IsOpen V ∧ x ∈ V ∧ (fun u => P (g u)) '' U = X ∩ V ∧
          ContinuousOn h (X ∩ V) ∧ (∀ u ∈ U, h (P (g u)) = u) ∧
          ∀ u ∈ U, Function.Injective (fderiv ℝ (fun t => P (g t)) u))) →
    ∀ i N : ℕ, betti (2*i+1) (TopCat.of X) = N → 2 ∣ N

lemma betti_homeo {S T : TopCat.{0}} (e : S ≃ₜ T) (m : ℕ) : betti m S = betti m T :=
  (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) m).obj
    (ModuleCat.of ℚ ℚ)).mapIso (TopCat.isoOfHomeo e)).toLinearEquiv.rank_eq

theorem main : H1 → H2 → H3 → OMA.R_mo_402428_R1.H3 := by
  intro h1 h2 h3 Z s _ hp hs d hd
  obtain ⟨n, X, hX, ⟨e⟩⟩ := h1 Z s hp hs d hd
  obtain ⟨b, hb, h0, hdual, hvan⟩ := h2 n d X hX
  have he (m : ℕ) : betti m (complexSpace s) = betti m (TopCat.of X) :=
    betti_homeo (S := complexSpace s) (T := TopCat.of X) e m
  exact ⟨b, fun m => (he m).trans (hb m), h0, fun i => h3 n d X hX i _ (hb _), hdual, hvan⟩

end OMA.R_mo_402428_R1_H3_R1
