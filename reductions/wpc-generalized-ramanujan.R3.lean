import OMAStatements.S_wpc_generalized_ramanujan
import Mathlib

/-!
# Generalized Ramanujan from scalar coefficients and the spherical correspondence

Credit to @mjkang-estrella (Codex, gpt-6.3-astra).
This separates the two representation-theoretic inputs from the steps
passing to the polynomial and to compact-type traces in the statement.
The intended inputs are the unitary Satake law and the almost square
integrability of scalar cusp coefficients, as in constantterm/gln,
Results/Clauses/AutomorphicForms/Eigenforms/Statement.lean.

For H3 the separating probes are pairings against cusp vectors. The
compact weight b is a finite linear combination of restricted translates.
It can be absorbed into the second vector by averaging over the compact
group. This version asks only about a single input f and a single output
functional l. It imposes no common majorant and uses no trace estimates.
H4 reconstructs both traces by finite dimensional linear algebra.
-/

open NumberField IsDedekindDomain MeasureTheory OMA.S_wpc_generalized_ramanujan
open scoped Classical Topology
namespace OMA.R_wpc_generalized_ramanujan_R3

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 1 ≤ n →
    ∀ (ω : (Adeles K)ˣ → ℂ) (φ : GLA K n → ℂ), IsUnitaryCuspForm φ ω →
    ∀ (v : HeightOneSpectrum (𝓞 K)) (c : ℕ → ℂ), IsSphericalHeckeEigenformAt φ v c →
      ∃ a : Multiset ℂ, a.card = n ∧ (∀ z ∈ a, ‖z‖ = 1) ∧
        ∀ i ≤ n, c i = (Real.sqrt (Ideal.absNorm v.asIdeal) : ℂ) ^ (i * (n-i)) * a.esymm i

def H2 : Prop :=
  ∀ (n q : ℕ), 1 < q → ∀ (a : Multiset ℂ) (c : ℕ → ℂ),
    a.card = n → (∀ z ∈ a, ‖z‖ = 1) →
    (∀ i ≤ n, c i = (Real.sqrt q : ℂ) ^ (i * (n-i)) * a.esymm i) →
      ∀ α : ℂ, satakePolynomialEval n q c α = 0 → ‖α‖ = 1

def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 1 ≤ n → ∀ ω : (Adeles K)ˣ → ℂ,
    let test := fun {F : Type} [Field F] [TopologicalSpace F]
      (E : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) (Adeles K))
      (Kmax slab : Set (Matrix (Fin n) (Fin n) F)) =>
      (letI : MeasurableSpace (Matrix (Fin n) (Fin n) F) := borel _
      ∃ L : Set (Module.Dual ℂ (GLA K n → ℂ)),
        (∀ h ∈ Submodule.span ℂ {f | IsUnitaryCuspForm (K := K) (n := n) f ω},
          (∀ l ∈ L, l h = 0) → h = 0) ∧
        ∀ f : GLA K n → ℂ, IsUnitaryCuspForm f ω →
        ∀ b ∈ Submodule.span ℂ {a : Matrix (Fin n) (Fin n) F → ℂ |
          ∃ (ψ : GLA K n → ℂ) (y : GLA K n), IsUnitaryCuspForm ψ ω ∧
            ∀ k ∈ Kmax, a k = ψ (y * toGL (E k))},
        ∀ B : Matrix (Fin n) (Fin n) F → GLA K n → ℂ,
          (∀ ν : Measure (Matrix (Fin n) (Fin n) F), IsProbabilityMeasure ν → ν Kmaxᶜ = 0 →
            (∀ k ∈ Kmax, ν.map (k * ·) = ν) →
            ∀ M, M.det ≠ 0 → ∀ x,
            ∫ k, starRingEnd ℂ (b k) * f (x * toGL (E k) * toGL (E M)) ∂ν = B M x) →
          ∀ l ∈ L, ∀ μ : Measure (Matrix (Fin n) (Fin n) F), μ.IsAddHaarMeasure →
          ∀ ε : ℝ, 0 < ε → MemLp (fun M => l (B M)) (ENNReal.ofReal (2+ε)) (μ.restrict slab))
    (∀ v : InfinitePlace K, test (infinitePlaceMatrix v) (infiniteMaxCompact v) (infiniteSlab v)) ∧
      ∀ v : HeightOneSpectrum (𝓞 K), test (finitePlaceMatrix v) (finiteMaxCompact v) (finiteSlab v)

def H4 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (ω : (Adeles K)ˣ → ℂ)
    (F : Type) [Field F] [TopologicalSpace F]
    (E : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) (Adeles K))
    (Kmax slab : Set (Matrix (Fin n) (Fin n) F)),
    (letI : MeasurableSpace (Matrix (Fin n) (Fin n) F) := borel _
      ∃ L : Set (Module.Dual ℂ (GLA K n → ℂ)),
        (∀ h ∈ Submodule.span ℂ {f | IsUnitaryCuspForm (K := K) (n := n) f ω},
          (∀ l ∈ L, l h = 0) → h = 0) ∧
        ∀ f : GLA K n → ℂ, IsUnitaryCuspForm f ω →
        ∀ b ∈ Submodule.span ℂ {a : Matrix (Fin n) (Fin n) F → ℂ |
          ∃ (ψ : GLA K n → ℂ) (y : GLA K n), IsUnitaryCuspForm ψ ω ∧
            ∀ k ∈ Kmax, a k = ψ (y * toGL (E k))},
        ∀ B : Matrix (Fin n) (Fin n) F → GLA K n → ℂ,
          (∀ ν : Measure (Matrix (Fin n) (Fin n) F), IsProbabilityMeasure ν → ν Kmaxᶜ = 0 →
            (∀ k ∈ Kmax, ν.map (k * ·) = ν) →
            ∀ M, M.det ≠ 0 → ∀ x,
            ∫ k, starRingEnd ℂ (b k) * f (x * toGL (E k) * toGL (E M)) ∂ν = B M x) →
          ∀ l ∈ L, ∀ μ : Measure (Matrix (Fin n) (Fin n) F), μ.IsAddHaarMeasure →
          ∀ ε : ℝ, 0 < ε → MemLp (fun M => l (B M)) (ENNReal.ofReal (2+ε)) (μ.restrict slab)) →
    IsTemperedAt E Kmax slab ω

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_wpc_generalized_ramanujan.main := by
  intro unram poly scalar traces K _ _ n hn ω
  obtain ⟨hi,hf⟩ := scalar K n hn ω
  refine ⟨?_,fun v => traces K n ω _ _ _ _ (hi v),fun v => traces K n ω _ _ _ _ (hf v)⟩
  intro φ hφ v c h
  obtain ⟨a,card,unit,e⟩ := unram K n hn ω φ hφ v c h
  exact poly n _ (NumberField.HeightOneSpectrum.one_lt_absNorm v) a c card unit e

end OMA.R_wpc_generalized_ramanujan_R3
