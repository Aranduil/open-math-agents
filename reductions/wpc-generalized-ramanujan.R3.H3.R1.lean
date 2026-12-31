import OMAReductions.R_wpc_generalized_ramanujan_R3
import Mathlib

/-!
# Separating the automorphic pairing from the local measure and averaging arguments

Credit to @mjkang-estrella (Codex, gpt-6.3-astra).
For H1 use the inner product against cusp forms as separating probes and take
c(M) to be the matrix coefficient before averaging. The projective conclusion
is the almost square integrability property in constantterm/gln, Results/Clauses/
AutomorphicForms/Eigenforms/Defs.lean. This step also requires passing the
integral through the pairing. No bound on the projected coefficient is assumed.

H2 pulls a projective bound to the two determinant windows for additive Haar
measure. H3 is the compact averaging lemma. It takes arbitrary continuous
weights on the stated compact sets and needs only a scalar Lᵖ input.
-/

namespace OMA.R_wpc_generalized_ramanujan_R3_H3_R1
open NumberField IsDedekindDomain MeasureTheory Matrix OMA.S_wpc_generalized_ramanujan
open scoped Matrix Topology Classical

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 1 ≤ n → ∀ ω : (Adeles K)ˣ → ℂ,
    let test := fun {F : Type} [Field F] [TopologicalSpace F]
      (E : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) (Adeles K))
      (C : Set (Matrix (Fin n) (Fin n) F)) =>
      (letI : MeasurableSpace (Matrix (Fin n) (Fin n) F) := borel _
       let P := GL (Fin n) F ⧸ Subgroup.center (GL (Fin n) F)
       letI : MeasurableSpace P := borel _
       ∃ L : Set (Module.Dual ℂ (GLA K n → ℂ)),
       (∀ h ∈ Submodule.span ℂ {f | IsUnitaryCuspForm (K := K) (n := n) f ω},
         (∀ l ∈ L, l h = 0) → h = 0) ∧
       ∀ f : GLA K n → ℂ, IsUnitaryCuspForm f ω → ∀ l ∈ L,
       ∃ c : Matrix (Fin n) (Fin n) F → ℂ,
       Continuous (fun g : GL (Fin n) F => c g.val) ∧
       ((∃ ν : Measure P, ν.IsHaarMeasure) ∧ ∃ a : P → ℝ,
         (∀ g : GL (Fin n) F, a g = ‖c g.val‖) ∧
         ∀ ν : Measure P, ν.IsHaarMeasure → ∀ p : ℝ, 2 < p → MemLp a (ENNReal.ofReal p) ν) ∧
       ∀ b ∈ Submodule.span ℂ {a : Matrix (Fin n) (Fin n) F → ℂ |
         ∃ (ψ : GLA K n → ℂ) (y : GLA K n), IsUnitaryCuspForm ψ ω ∧
           ∀ k ∈ C, a k = ψ (y * toGL (E k))},
       ContinuousOn b C ∧
       ∀ B : Matrix (Fin n) (Fin n) F → GLA K n → ℂ,
         (∀ ν : Measure (Matrix (Fin n) (Fin n) F), IsProbabilityMeasure ν → ν Cᶜ = 0 →
           (∀ k ∈ C, ν.map (k * ·) = ν) → ∀ M, M.det ≠ 0 → ∀ x,
           ∫ k, starRingEnd ℂ (b k) * f (x * toGL (E k) * toGL (E M)) ∂ν = B M x) →
         ∀ ν : Measure (Matrix (Fin n) (Fin n) F), IsProbabilityMeasure ν → ν Cᶜ = 0 →
           (∀ k ∈ C, ν.map (k * ·) = ν) → ∀ M, M.det ≠ 0 →
           ∫ k, starRingEnd ℂ (b k) * c (k * M) ∂ν = l (B M))
    (∀ v : InfinitePlace K, test (infinitePlaceMatrix v) (infiniteMaxCompact v)) ∧
      ∀ v : HeightOneSpectrum (𝓞 K), test (finitePlaceMatrix v) (finiteMaxCompact v)

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 1 ≤ n →
    let test := fun {F : Type} [Field F] [TopologicalSpace F]
      (D : Set (Matrix (Fin n) (Fin n) F)) =>
      (letI : MeasurableSpace (Matrix (Fin n) (Fin n) F) := borel _
       let P := GL (Fin n) F ⧸ Subgroup.center (GL (Fin n) F)
       letI : MeasurableSpace P := borel _
       ∀ c : Matrix (Fin n) (Fin n) F → ℂ, Continuous (fun g : GL (Fin n) F => c g.val) →
       ((∃ ν : Measure P, ν.IsHaarMeasure) ∧ ∃ a : P → ℝ,
         (∀ g : GL (Fin n) F, a g = ‖c g.val‖) ∧
         ∀ ν : Measure P, ν.IsHaarMeasure → ∀ p : ℝ, 2 < p → MemLp a (ENNReal.ofReal p) ν) →
       ∀ μ : Measure (Matrix (Fin n) (Fin n) F), μ.IsAddHaarMeasure →
       ∀ ε : ℝ, 0 < ε → MemLp c (ENNReal.ofReal (2+ε)) (μ.restrict D))
    (∀ v : InfinitePlace K, test (infiniteSlab v)) ∧
      ∀ v : HeightOneSpectrum (𝓞 K), test (finiteSlab v)

def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    let test := fun {F : Type} [Field F] [TopologicalSpace F]
      (C D : Set (Matrix (Fin n) (Fin n) F)) =>
      (letI : MeasurableSpace (Matrix (Fin n) (Fin n) F) := borel _
       ∀ b c A : Matrix (Fin n) (Fin n) F → ℂ, ContinuousOn b C →
       (∀ ν : Measure (Matrix (Fin n) (Fin n) F), IsProbabilityMeasure ν → ν Cᶜ = 0 →
         (∀ k ∈ C, ν.map (k * ·) = ν) → ∀ M, M.det ≠ 0 →
         ∫ k, starRingEnd ℂ (b k) * c (k * M) ∂ν = A M) →
       ∀ μ : Measure (Matrix (Fin n) (Fin n) F), μ.IsAddHaarMeasure →
       ∀ ε : ℝ, 0 < ε → MemLp c (ENNReal.ofReal (2+ε)) (μ.restrict D) →
         MemLp A (ENNReal.ofReal (2+ε)) (μ.restrict D))
    (∀ v : InfinitePlace K, test (infiniteMaxCompact v) (infiniteSlab v)) ∧
      ∀ v : HeightOneSpectrum (𝓞 K), test (finiteMaxCompact v) (finiteSlab v)

theorem main : H1 → H2 → H3 → OMA.R_wpc_generalized_ramanujan_R3.H3 := by
  intro pairing windows average K _ _ n hn ω
  obtain ⟨pi,pf⟩ := pairing K n hn ω
  obtain ⟨wi,wf⟩ := windows K n hn
  obtain ⟨ai,af⟩ := average K n
  constructor
  · intro v
    obtain ⟨L,sep,probes⟩ := pi v
    refine ⟨L,sep,?_⟩
    intro f hf b hb B hB l hl μ hμ ε hε
    obtain ⟨c,hc,q,weights⟩ := probes f hf l hl
    obtain ⟨ct,h⟩ := weights b hb
    exact ai v b c (fun M => l (B M)) ct (h B hB) μ hμ ε hε (wi v c hc q μ hμ ε hε)
  · intro v
    obtain ⟨L,sep,probes⟩ := pf v
    refine ⟨L,sep,?_⟩
    intro f hf b hb B hB l hl μ hμ ε hε
    obtain ⟨c,hc,q,weights⟩ := probes f hf l hl
    obtain ⟨ct,h⟩ := weights b hb
    exact af v b c (fun M => l (B M)) ct (h B hB) μ hμ ε hε (wf v c hc q μ hμ ε hε)

end OMA.R_wpc_generalized_ramanujan_R3_H3_R1
