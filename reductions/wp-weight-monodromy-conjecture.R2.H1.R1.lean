import OMAReductions.R_wp_weight_monodromy_conjecture_R2
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

namespace OMA.R_wp_weight_monodromy_conjecture_R2_H1_R1

open OMA.S_wp_weight_monodromy_conjecture AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry Padic TensorProduct

noncomputable section

/-- Geometric input in exponential form. The selected inertia element
acts by a truncated exponential with linear coefficient one. For the
others only a positive power is needed, and that power is allowed any
commuting multiple of the logarithm as its difference from the identity.
The Frobenius weight test still takes place after a finite extension. -/
def H1 : Prop :=
  ∀ (K : Type) [NormedField K] [CompleteSpace K] (D : LocalData K)
    (X : Scheme.{0}) (f : X ⟶ FieldSpec K), Smooth f → IsProper f →
    ∀ (ℓ i : ℕ) [Fact ℓ.Prime], ℓ ≠ D.p →
    let Y := GeometricFiber f
    let H := Y.EllAdicCohomology ℓ i
    ∃ S : ℤ_[ℓ] →+* AddMonoid.End H, IsCohomologyScalarAction Y ℓ i S ∧
      letI : Module ℤ_[ℓ] H := Module.compHom H S
      ∃ (d : ℕ) (B : (ℚ_[ℓ] ⊗[ℤ_[ℓ]] H) ≃ₗ[ℚ_[ℓ]] Coordinates ℓ d)
        (ρ : Galois K →* (Coordinates ℓ d ≃ₗ[ℚ_[ℓ]] Coordinates ℓ d)),
        (∀ σ : Galois K, ∃ (e : Y ≅ Y) (A : AddMonoid.End H),
          IsGeometricAutomorphism f σ e ∧ IsCohomologyPullback Y ℓ i e A ∧
          ∀ (r : ℚ_[ℓ]) (ξ : H), ρ σ (B (r ⊗ₜ[ℤ_[ℓ]] ξ)) =
            B (r ⊗ₜ[ℤ_[ℓ]] (A ξ))) ∧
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

/-- A polynomial in a filtration-lowering map preserves the filtration,
and multiplication by its square lowers by four. -/
def H2 : Prop :=
  ∀ (ℓ d : ℕ) [Fact ℓ.Prime] (N : Module.End ℚ_[ℓ] (Coordinates ℓ d))
    (M : ℤ → Submodule ℚ_[ℓ] (Coordinates ℓ d)), IsMonodromyFiltration N M →
    ∀ (m : ℕ) (a : ℕ → ℚ_[ℓ]), let C := ∑ j ∈ Finset.range m, a j • N^j
    Commute N C ∧ ∀ j x, x ∈ M j → (N^2 * C) x ∈ M (j - 4)

/-- A nilpotent endomorphism with a commuting quadratic perturbation
is divisible by that perturbation of itself, on either side. -/
def H3 : Prop :=
  ∀ (ℓ d : ℕ) [Fact ℓ.Prime] (N C : Module.End ℚ_[ℓ] (Coordinates ℓ d)),
    IsNilpotent N → Commute N C → let T := N + N^2 * C
    ∃ V, Commute T V ∧ N = T * V

/-- Divisibility by N descends through positive powers of a unipotent
operator in the centralizer of N, even if the exponent is divisible by ℓ. -/
def H4 : Prop :=
  ∀ (ℓ d : ℕ) [Fact ℓ.Prime] (N A : Module.End ℚ_[ℓ] (Coordinates ℓ d)),
    IsNilpotent A → Commute N A → ∀ e : ℕ, 0 < e →
    (∃ U, Commute N U ∧ (1+A)^e - 1 = N*U) →
    ∃ V, Commute N V ∧ A = N*V

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_weight_monodromy_conjecture_R2.H1 := by
  intro geom low invert descend K _ _ D X f hs hp ℓ i _ hd
  obtain ⟨S, hS, rest⟩ := geom K D X f hs hp ℓ i hd
  refine ⟨S, hS, ?_⟩
  obtain ⟨d, B, ρ, hρ, σ, N, M, hσ, hM, nil, ⟨m, hm⟩, powers, stable, pure⟩ := rest
  obtain ⟨hc, hfil⟩ := low ℓ d N M hM m (fun j => ((j+2).factorial : ℚ_[ℓ])⁻¹)
  refine ⟨d, B, ρ, hρ, σ, N, M, hσ, hM, ?_, ?_, ?_, stable, pure⟩
  · rw [hm, add_sub_cancel_left]
    exact hfil
  · rw [hm]
    exact invert ℓ d N _ nil hc
  · intro τ hτ hu
    obtain ⟨comm, e, he, mul⟩ := powers τ hτ
    exact descend ℓ d N _ hu comm e he mul

end

end OMA.R_wp_weight_monodromy_conjecture_R2_H1_R1
