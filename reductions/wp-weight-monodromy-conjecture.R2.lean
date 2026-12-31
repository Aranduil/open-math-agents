import OMAStatements.S_wp_weight_monodromy_conjecture
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

namespace OMA.R_wp_weight_monodromy_conjecture_R2

open OMA.S_wp_weight_monodromy_conjecture AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry Padic TensorProduct

noncomputable section

/-- Geometric input in the logarithmic formulation. On a small inertia
subgroup take N = log(ρ σ) for a generator of the monodromy line. Then
T = ρ σ - 1 has linear term N and N is a polynomial multiple of T.
Every other unipotent inertia difference is a polynomial multiple of N.
Allow the Frobenius purity test after a positive power, for instance
after making a finite extension. -/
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
          (∀ j x, x ∈ M j → (unipotentPart (ρ σ) - N) x ∈ M (j - 4)) ∧
          (∃ C, Commute (unipotentPart (ρ σ)) C ∧ N = unipotentPart (ρ σ) * C) ∧
          (∀ τ, D.IsInertia τ → IsNilpotent (unipotentPart (ρ τ)) →
            ∃ U, Commute N U ∧ unipotentPart (ρ τ) = N * U) ∧
          (∀ (τ : Galois K) (j : ℤ) (x : Coordinates ℓ d), x ∈ M j → ρ τ x ∈ M j) ∧
          ∀ φ : Galois K, D.IsGeometricFrobenius φ → ∃ e : ℕ, 0 < e ∧ ∀ j : ℤ,
            IsPureOnGrade M j (ρ φ ^ e) ((D.p ^ D.exponent) ^ e) ((i : ℤ) + j)

/-- Changing a lowering map by a term two filtration levels deeper
preserves all opposite-grade isomorphisms. -/
def H2 : Prop :=
  ∀ (ℓ d : ℕ) [Fact ℓ.Prime] (N T : Module.End ℚ_[ℓ] (Coordinates ℓ d))
    (M : ℤ → Submodule ℚ_[ℓ] (Coordinates ℓ d)),
    IsMonodromyFiltration N M →
    (∀ j x, x ∈ M j → (T - N) x ∈ M (j - 4)) →
    IsNilpotent T ∧ IsMonodromyFiltration T M

/-- Simultaneous maximality of the ranks of all powers. -/
def H3 : Prop :=
  ∀ (ℓ d : ℕ) [Fact ℓ.Prime] (N T A : Module.End ℚ_[ℓ] (Coordinates ℓ d)),
    (∃ C, Commute T C ∧ N = T * C) → (∃ U, Commute N U ∧ A = N * U) →
    ∀ k : ℕ, Module.finrank ℚ_[ℓ] (LinearMap.range (A ^ k)) ≤
      Module.finrank ℚ_[ℓ] (LinearMap.range (T ^ k))

/-- Descend purity on a subquotient from one power of Frobenius. -/
def H4 : Prop :=
  ∀ (ℓ d : ℕ) [Fact ℓ.Prime] (M : ℤ → Submodule ℚ_[ℓ] (Coordinates ℓ d))
    (A : Coordinates ℓ d ≃ₗ[ℚ_[ℓ]] Coordinates ℓ d) (q e : ℕ) (w j : ℤ),
    (∀ k x, x ∈ M k → A x ∈ M k) → 0 < e →
    IsPureOnGrade M j (A ^ e) (q ^ e) w → IsPureOnGrade M j A q w

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_wp_weight_monodromy_conjecture.main := by
  intro hgeom hfil hrank hdesc K _ _ D X f hs hp ℓ i _ hd
  obtain ⟨S, hS, rest⟩ := hgeom K D X f hs hp ℓ i hd
  refine ⟨S, hS, ?_⟩
  obtain ⟨d, B, ρ, hρ, σ, N, M, hσ, hM, hdiff, hN, hmul, hstable, hpure⟩ := rest
  obtain ⟨hT, hTM⟩ := hfil ℓ d N (unipotentPart (ρ σ)) M hM hdiff
  refine ⟨d, B, ρ, hρ, σ, hσ, hT, ?_, M, hTM, hstable, ?_⟩
  · intro τ hτ hu
    exact hrank ℓ d N _ _ hN (hmul τ hτ hu)
  · intro φ hφ j
    obtain ⟨e, he, hw⟩ := hpure φ hφ
    exact hdesc ℓ d M (ρ φ) _ e _ j (hstable φ) he (hw j)

end

end OMA.R_wp_weight_monodromy_conjecture_R2
