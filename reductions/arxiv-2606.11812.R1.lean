import OMAStatements.S_arxiv_2606_11812

namespace OMA.R_arxiv_2606_11812_R1

open OMA.S_arxiv_2606_11812
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

def H1 : Prop :=
  ∀ (α κ : ℝ), 0 < α → 0 < κ →
    ∀ (χ : Plane → ℝ), IsCutoff χ →
    ∀ (p : ℝ≥0∞), 1 < p → p ≤ 2 →
    ∀ (u₀ : Plane → Plane) (m₀ : Plane → ℝ),
    let s := 1 + 2 * (p⁻¹).toReal
    let energyData := p ≤ 2 ∨
      (2 < p ∧ p < ⊤ ∧ MemLp u₀ 2 volume ∧ MemLp m₀ 2 volume)
    let vorticityData := fun q : ℝ≥0∞ => 1 < q ∧ q < 2 ∧
      MemLp (curl u₀) q volume ∧ MemLp m₀ q volume
    ContDiff ℝ 1 u₀ → IsDivergenceFree u₀ →
    MemBesov χ p s u₀ → MemBesov χ p (s - 1) m₀ →
    (energyData ∨ (2 < p ∧ ∃ q, vorticityData q)) →
    ∃ (u : ℝ → Plane → Plane) (m : ℝ → Plane → ℝ),
      u 0 = u₀ ∧ (m 0 =ᵐ[volume] m₀) ∧
      (∀ t ≥ 0, ContDiff ℝ 1 (u t) ∧ Continuous (m t) ∧
        MemBesov χ p s (u t) ∧ MemBesov χ p (s - 1) (m t)) ∧
      ContinuousInNorm (besovNorm χ p s) u ∧
      ContinuousInNorm (besovNorm χ p (s - 1)) m ∧
      LocallyIntegrableInTime (fun t => besovNorm χ p (s + 1) (m t)) ∧
      SatisfiesSystem α κ u m ∧
      (energyData → HasEnergyRegularity u m) ∧
      (2 < p → ∀ q, vorticityData q → HasVorticityRegularity q u m) ∧
      (p = ⊤ → ∀ q, vorticityData q → HasEndpointVelocity q u)

def H2 : Prop :=
  ∀ (α κ : ℝ), 0 < α → 0 < κ →
    ∀ (χ : Plane → ℝ), IsCutoff χ →
    ∀ (p : ℝ≥0∞), 2 < p → p < ⊤ →
    ∀ (u₀ : Plane → Plane) (m₀ : Plane → ℝ),
    let s := 1 + 2 * (p⁻¹).toReal
    let energyData := p ≤ 2 ∨
      (2 < p ∧ p < ⊤ ∧ MemLp u₀ 2 volume ∧ MemLp m₀ 2 volume)
    let vorticityData := fun q : ℝ≥0∞ => 1 < q ∧ q < 2 ∧
      MemLp (curl u₀) q volume ∧ MemLp m₀ q volume
    ContDiff ℝ 1 u₀ → IsDivergenceFree u₀ →
    MemBesov χ p s u₀ → MemBesov χ p (s - 1) m₀ →
    (energyData ∨ (2 < p ∧ ∃ q, vorticityData q)) →
    ∃ (u : ℝ → Plane → Plane) (m : ℝ → Plane → ℝ),
      u 0 = u₀ ∧ (m 0 =ᵐ[volume] m₀) ∧
      (∀ t ≥ 0, ContDiff ℝ 1 (u t) ∧ Continuous (m t) ∧
        MemBesov χ p s (u t) ∧ MemBesov χ p (s - 1) (m t)) ∧
      ContinuousInNorm (besovNorm χ p s) u ∧
      ContinuousInNorm (besovNorm χ p (s - 1)) m ∧
      LocallyIntegrableInTime (fun t => besovNorm χ p (s + 1) (m t)) ∧
      SatisfiesSystem α κ u m ∧
      (energyData → HasEnergyRegularity u m) ∧
      (2 < p → ∀ q, vorticityData q → HasVorticityRegularity q u m) ∧
      (p = ⊤ → ∀ q, vorticityData q → HasEndpointVelocity q u)

def H3 : Prop :=
  ∀ (α κ : ℝ), 0 < α → 0 < κ →
    ∀ (χ : Plane → ℝ), IsCutoff χ →
    ∀ (u₀ : Plane → Plane) (m₀ : Plane → ℝ),
    let s := 1 + 2 * ((⊤ : ℝ≥0∞)⁻¹).toReal
    let energyData := (⊤ : ℝ≥0∞) ≤ 2 ∨
      (2 < (⊤ : ℝ≥0∞) ∧ (⊤ : ℝ≥0∞) < ⊤ ∧ MemLp u₀ 2 volume ∧ MemLp m₀ 2 volume)
    let vorticityData := fun q : ℝ≥0∞ => 1 < q ∧ q < 2 ∧
      MemLp (curl u₀) q volume ∧ MemLp m₀ q volume
    ContDiff ℝ 1 u₀ → IsDivergenceFree u₀ →
    MemBesov χ ⊤ s u₀ → MemBesov χ ⊤ (s - 1) m₀ →
    (energyData ∨ (2 < (⊤ : ℝ≥0∞) ∧ ∃ q, vorticityData q)) →
    ∃ (u : ℝ → Plane → Plane) (m : ℝ → Plane → ℝ),
      u 0 = u₀ ∧ (m 0 =ᵐ[volume] m₀) ∧
      (∀ t ≥ 0, ContDiff ℝ 1 (u t) ∧ Continuous (m t) ∧
        MemBesov χ ⊤ s (u t) ∧ MemBesov χ ⊤ (s - 1) (m t)) ∧
      ContinuousInNorm (besovNorm χ ⊤ s) u ∧
      ContinuousInNorm (besovNorm χ ⊤ (s - 1)) m ∧
      LocallyIntegrableInTime (fun t => besovNorm χ ⊤ (s + 1) (m t)) ∧
      SatisfiesSystem α κ u m ∧
      (energyData → HasEnergyRegularity u m) ∧
      (2 < (⊤ : ℝ≥0∞) → ∀ q, vorticityData q → HasVorticityRegularity q u m) ∧
      ((⊤ : ℝ≥0∞) = ⊤ → ∀ q, vorticityData q → HasEndpointVelocity q u)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2606_11812.main := by
  intro hle hmid htop α κ hα hκ χ hχ p hp u₀ m₀
  dsimp only [H1, H2, H3] at hle hmid htop
  dsimp only
  intro hcd hdiv hu hm hdata
  by_cases h1 : p ≤ 2
  · exact hle α κ hα hκ χ hχ p hp h1 u₀ m₀ hcd hdiv hu hm hdata
  · by_cases h2 : p = ⊤
    · subst h2
      exact htop α κ hα hκ χ hχ u₀ m₀ hcd hdiv hu hm hdata
    · exact hmid α κ hα hκ χ hχ p (not_le.mp h1) (lt_top_iff_ne_top.mpr h2) u₀ m₀ hcd hdiv hu hm hdata

end OMA.R_arxiv_2606_11812_R1
