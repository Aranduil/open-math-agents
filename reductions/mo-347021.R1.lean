import OMAStatements.S_mo_347021
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra)
-- https://mathoverflow.net/questions/347021
-- Hajir and Maire, Extensions of number fields with wild ramification
-- of bounded depth, sections 4 and 7 (https://arxiv.org/abs/math/0112319).
-- H1 is the exact finite-image input in constantterm/gln, Apache-2.0:
-- https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/FontaineMazur/WeightZeroStatement.lean
-- Its proof is weightZeroImpliesFiniteImage in WeightZeroFiniteImage.lean.
-- The current Mathlib environment leaves this as a separate input.

namespace OMA.R_mo_347021_R1

open NumberField Filter Set AlgEquiv OMA.S_mo_347021
open scoped ContDiff Manifold

/-- Tame Fontaine–Mazur in representation form. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ)
    (ρ : Gal(AlgebraicClosure K/K) →* GL (Fin r) (PadicAlgCl ℓ)),
    Continuous ρ →
    {𝔭 : Ideal (𝓞 K) | ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧
      ∃ σ ∈ 𝔓.inertia Gal(AlgebraicClosure K/K), ρ σ ≠ 1}.Finite →
    (∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.IsMaximal → (ℓ : 𝓞 (AlgebraicClosure K)) ∈ 𝔓 →
      (ρ '' 𝔓.inertia Gal(AlgebraicClosure K/K)).Finite) →
    (Set.range ρ).Finite

/-- Linearity of compact p-adic analytic groups. Passing to a finite
extension of the coefficient field is harmless. -/
def H2 : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [ChartedSpace (Fin d → ℚ_[p]) G],
    IsManifold (𝓘(ℚ_[p], Fin d → ℚ_[p])) ω G →
    LieGroup (𝓘(ℚ_[p], Fin d → ℚ_[p])) ω G →
    ∃ n : ℕ, ∃ ρ : G →* GL (Fin n) (PadicAlgCl p), Continuous ρ ∧ Function.Injective ρ

/-- Horizontal ramification. A uniform bound on the root discriminants
bounds the set of ramified primes. No Lie hypothesis is needed. -/
def H3 : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [Algebra K L]
    [IsGalois K L] [Algebra L (AlgebraicClosure K)] [IsScalarTower K L (AlgebraicClosure K)],
    ∀ B : ℝ, (∀ (E : IntermediateField K L) [NumberField E], rootDiscriminant E ≤ B) →
      {𝔭 : Ideal (𝓞 K) | ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧
        ∃ σ ∈ 𝔓.inertia Gal(AlgebraicClosure K/K), restrictNormalHom L σ ≠ 1}.Finite

/-- Vertical ramification. Bounded root discriminants preclude infinite
inertia above p in a p-adic Lie extension (the classical local input
is Sen's ramification theorem). -/
def H4 : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [Algebra K L]
    [IsGalois K L] [Algebra L (AlgebraicClosure K)] [IsScalarTower K L (AlgebraicClosure K)]
    (p d : ℕ) [Fact p.Prime] [ChartedSpace (Fin d → ℚ_[p]) Gal(L/K)],
    IsManifold (𝓘(ℚ_[p], Fin d → ℚ_[p])) ω Gal(L/K) →
    LieGroup (𝓘(ℚ_[p], Fin d → ℚ_[p])) ω Gal(L/K) →
    ∀ B : ℝ, (∀ (E : IntermediateField K L) [NumberField E], rootDiscriminant E ≤ B) →
      ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.IsMaximal → (p : 𝓞 (AlgebraicClosure K)) ∈ 𝔓 →
        ((restrictNormalHom L : Gal(AlgebraicClosure K/K) →* Gal(L/K)) ''
          𝔓.inertia Gal(AlgebraicClosure K/K)).Finite

-- Restriction argument adapted from constantterm/gln (Apache-2.0),
-- Reciprocity/FontaineMazur/Comparison/Ramification/Inertia.lean, lines 126–135.
theorem continuous_restrict (K E L : Type) [Field K] [Field E] [Field L] [Algebra K E]
    [Algebra K L] [Algebra E L] [IsScalarTower K E L] [Normal K E] :
    Continuous (restrictNormalHom E : Gal(L/K) →* Gal(E/K)) := by
  refine continuous_of_continuousAt_one _ fun s hs => ?_
  rw [map_one, krullTopology_mem_nhds_one_iff] at hs
  obtain ⟨F, hF, hs⟩ := hs
  rw [Filter.mem_map, krullTopology_mem_nhds_one_iff]
  refine ⟨F.map (IsScalarTower.toAlgHom K E L),
    (F.equivMap (IsScalarTower.toAlgHom K E L)).toLinearEquiv.finiteDimensional,
    fun σ hσ => hs fun x => (algebraMap E L).injective ?_⟩
  exact (restrictNormal_commutes σ E x.1).trans (hσ ⟨_, x.1, x.2, rfl⟩)

theorem finite_of_bounded (tame : H1) (linear : H2) (horizontal : H3) (vertical : H4)
    (K L : Type) [Field K] [NumberField K] [Field L] [Algebra K L]
    [IsGalois K L] (p d : ℕ) [Fact p.Prime] [ChartedSpace (Fin d → ℚ_[p]) Gal(L/K)]
    (hm : IsManifold (𝓘(ℚ_[p], Fin d → ℚ_[p])) ω Gal(L/K))
    (hl : LieGroup (𝓘(ℚ_[p], Fin d → ℚ_[p])) ω Gal(L/K))
    (B : ℝ) (bound : ∀ (E : IntermediateField K L) [NumberField E], rootDiscriminant E ≤ B) :
    FiniteDimensional K L := by
  let i : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let : Algebra L (AlgebraicClosure K) := i.toRingHom.toAlgebra
  have : IsScalarTower K L (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq fun x => (i.commutes x).symm
  let r : Gal(AlgebraicClosure K/K) →* Gal(L/K) := restrictNormalHom L
  have hr : Continuous r := continuous_restrict _ _ _
  have hs : Function.Surjective r := restrictNormalHom_surjective _
  obtain ⟨n,ρ,hc,hj⟩ := linear p d Gal(L/K) hm hl
  have hf : (Set.range (ρ.comp r)).Finite := by
    refine tame K p n (ρ.comp r) (hc.comp hr) ?_ ?_
    · refine (horizontal K L B bound).subset ?_
      rintro q ⟨Q,m,hq,σ,hσ,hn⟩
      refine ⟨Q,m,hq,σ,hσ,fun h => hn ?_⟩
      exact (congrArg ρ h).trans (map_one ρ)
    · intro Q hQ hp
      change ((ρ ∘ r) '' _).Finite
      rw [image_comp]
      exact (vertical K L p d hm hl B bound Q hQ hp).image ρ
  have hρ : (Set.range ρ).Finite := by
    apply hf.subset
    rintro _ ⟨τ,rfl⟩
    obtain ⟨σ,rfl⟩ := hs τ
    exact ⟨σ,rfl⟩
  have : Finite Gal(L/K) := (Set.finite_range_iff hj).mp hρ
  exact IsGalois.finiteDimensional_of_finite K L

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_347021.main := by
  intro h1 h2 h3 h4 K L _ _ _ _ _ p d _ _ hm hl hinf
  have hu (n : ℕ) : ∃ E : IntermediateField K L, ∃ _ : NumberField E,
      (n:ℝ) < rootDiscriminant E := by
    by_contra! h
    exact hinf (finite_of_bounded h1 h2 h3 h4 K L p d hm hl n h)
  choose E hE high using hu
  let v (n : ℕ) : ℝ := @rootDiscriminant (E n) _ (hE n)
  have ht : Tendsto v atTop atTop :=
    tendsto_atTop_mono (fun n => (high n).le) tendsto_natCast_atTop_atTop
  obtain ⟨φ,hφ,hv⟩ := strictMono_subseq_of_tendsto_atTop ht
  refine ⟨fun n => E (φ n),fun n => hE (φ n),?_,ht.comp hφ.tendsto_atTop⟩
  intro x y hxy
  have hc (F G : IntermediateField K L) [NumberField F] [NumberField G] (h : F = G) :
      rootDiscriminant F = rootDiscriminant G := by subst G; rfl
  exact hv.injective (@hc _ _ (hE (φ x)) (hE (φ y)) hxy)

end OMA.R_mo_347021_R1
