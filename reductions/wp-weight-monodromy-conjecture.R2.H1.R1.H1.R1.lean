import OMAReductions.R_wp_weight_monodromy_conjecture_R2_H1_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

namespace OMA.R_wp_weight_monodromy_conjecture_R2_H1_R1_H1_R1

open OMA.S_wp_weight_monodromy_conjecture AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry Padic TensorProduct

noncomputable section

/-- Comparison with the rational local system and its pure
Weil–Deligne data, given the geometric maps on integral cohomology.
No construction of the automorphisms or of the maps on Ext is
required in this input. -/
def H1 : Prop :=
  ∀ (K : Type) [NormedField K] [CompleteSpace K] (D : LocalData K)
    (X : Scheme.{0}) (f : X ⟶ FieldSpec K), Smooth f → IsProper f →
    ∀ (ℓ i : ℕ) [Fact ℓ.Prime], ℓ ≠ D.p →
    let Y := GeometricFiber f
    let H := Y.EllAdicCohomology ℓ i
    ∀ S : ℤ_[ℓ] →+* AddMonoid.End H, IsCohomologyScalarAction Y ℓ i S →
    ∀ (e : Galois K → (Y ≅ Y)) (A : Galois K → AddMonoid.End H),
    (∀ σ, IsGeometricAutomorphism f σ (e σ) ∧ IsCohomologyPullback Y ℓ i (e σ) (A σ) ∧
      ∀ (r : ℤ_[ℓ]) (ξ : H), A σ (S r ξ) = S r (A σ ξ)) →
      letI : Module ℤ_[ℓ] H := Module.compHom H S
      ∃ (d : ℕ) (B : (ℚ_[ℓ] ⊗[ℤ_[ℓ]] H) ≃ₗ[ℚ_[ℓ]] Coordinates ℓ d)
        (ρ : Galois K →* (Coordinates ℓ d ≃ₗ[ℚ_[ℓ]] Coordinates ℓ d)),
        (∀ (σ : Galois K) (r : ℚ_[ℓ]) (ξ : H), ρ σ (B (r ⊗ₜ[ℤ_[ℓ]] ξ)) =
          B (r ⊗ₜ[ℤ_[ℓ]] (A σ ξ))) ∧
        ∃ (σ : Galois K) (N : Module.End ℚ_[ℓ] (Coordinates ℓ d))
          (M : ℤ → Submodule ℚ_[ℓ] (Coordinates ℓ d)),
          D.IsInertia σ ∧ IsMonodromyFiltration N M ∧
          IsNilpotent N ∧
          (∃ m : ℕ, unipotentPart (ρ σ) =
            N + N^2 * ∑ j ∈ Finset.range m, (((j+2).factorial : ℚ_[ℓ])⁻¹ • N^j)) ∧
          (∀ τ, D.IsInertia τ → Commute N (unipotentPart (ρ τ)) ∧
            ∃ e : ℕ, 0 < e ∧ ∃ U, Commute N U ∧
              (1 + unipotentPart (ρ τ))^e - 1 = N * U) ∧
          (∀ (τ : Galois K) (j : ℤ) (x : Coordinates ℓ d), x ∈ M j → ρ τ x ∈ M j) ∧
          ∀ φ : Galois K, D.IsGeometricFrobenius φ → ∃ e : ℕ, 0 < e ∧ ∀ j : ℤ,
            IsPureOnGrade M j (ρ φ ^ e) ((D.p ^ D.exponent) ^ e) ((i : ℤ) + j)

/-- Continuous coefficient multiplication gives a unique ring
action on pro-étale cohomology, functorially induced on Ext. -/
def H2 : Prop :=
  ∀ (Y : Scheme.{0}) (ℓ i : ℕ) [Fact ℓ.Prime],
    ∃! S, IsCohomologyScalarAction Y ℓ i S

/-- The lift to the geometric fiber exists and is unique. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] (X : Scheme.{0}) (f : X ⟶ FieldSpec K) (σ : Galois K),
    ∃! e, IsGeometricAutomorphism f σ e

/-- Rebase the pro-étale site by any automorphism, including on
the constant sheaf and the sheaf of continuous coefficients. The
induced pullback on Ext commutes with coefficient multiplication. -/
def H4 : Prop :=
  ∀ (Y : Scheme.{0}) (e : Y ≅ Y) (ℓ i : ℕ) [Fact ℓ.Prime],
    let H := Y.EllAdicCohomology ℓ i
    ∃ A : AddMonoid.End H, IsCohomologyPullback Y ℓ i e A ∧
      ∀ S : ℤ_[ℓ] →+* AddMonoid.End H, IsCohomologyScalarAction Y ℓ i S →
        ∀ (r : ℤ_[ℓ]) (ξ : H), A (S r ξ) = S r (A ξ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_weight_monodromy_conjecture_R2_H1_R1.H1 := by
  intro compare coefficients baseChange pull K _ _ D X f hs hp ℓ i _ hd
  let Y := GeometricFiber f
  obtain ⟨S, hS, _⟩ := coefficients Y ℓ i
  choose e he using fun σ => (baseChange K X f σ).exists
  choose A hA using fun σ => pull Y (e σ) ℓ i
  obtain ⟨d, B, ρ, hρ, w⟩ := compare K D X f hs hp ℓ i hd S hS e A
    (fun σ => ⟨he σ, (hA σ).1, (hA σ).2 S hS⟩)
  exact ⟨S, hS, d, B, ρ, fun σ => ⟨e σ, A σ, he σ, (hA σ).1, hρ σ⟩, w⟩

end
end OMA.R_wp_weight_monodromy_conjecture_R2_H1_R1_H1_R1
