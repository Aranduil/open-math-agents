import OMAStatements.S_wp_grand_riemann_hypothesis

namespace OMA.R_wp_grand_riemann_hypothesis_R2

open IsDedekindDomain NumberField OMA.S_wp_grand_riemann_hypothesis

/-- Non-vanishing of automorphic `GL_n` `L`-functions (`n ≥ 1`) on the closed half-plane
`Re s ≥ 1` (Jacquet–Shalika non-vanishing). -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 1 ≤ n →
  ∀ (φ : GLA K n → ℂ) (ω : (Adeles K)ˣ → ℂ), IsUnitaryCuspForm φ ω →
  ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (c : HeightOneSpectrum (𝓞 K) → ℕ → ℂ),
    (∀ v, v ∉ S → IsSphericalHeckeEigenformAt φ v (c v)) →
  ∀ (F : ℂ → ℂ) (E : Finset ℂ), DifferentiableOn ℂ F (↑E)ᶜ →
    (∀ s : ℂ, 1 < s.re → F s = partialLFunction K n S c s) →
    ∀ s : ℂ, s ∉ E → 1 ≤ s.re → F s ≠ 0

/-- Critical-strip Grand Riemann Hypothesis (`1/2 < Re s < 1`) for `GL_1` and `GL_2` cuspidal
automorphic `L`-functions (`n ≤ 2`). -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 1 ≤ n → n ≤ 2 →
  ∀ (φ : GLA K n → ℂ) (ω : (Adeles K)ˣ → ℂ), IsUnitaryCuspForm φ ω →
  ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (c : HeightOneSpectrum (𝓞 K) → ℕ → ℂ),
    (∀ v, v ∉ S → IsSphericalHeckeEigenformAt φ v (c v)) →
  ∀ (F : ℂ → ℂ) (E : Finset ℂ), DifferentiableOn ℂ F (↑E)ᶜ →
    (∀ s : ℂ, 1 < s.re → F s = partialLFunction K n S c s) →
    ∀ s : ℂ, s ∉ E → 1 / 2 < s.re → s.re < 1 → F s ≠ 0

/-- Critical-strip Grand Riemann Hypothesis (`1/2 < Re s < 1`) for higher-rank `GL_n` (`n ≥ 3`)
cuspidal automorphic `L`-functions. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 3 ≤ n →
  ∀ (φ : GLA K n → ℂ) (ω : (Adeles K)ˣ → ℂ), IsUnitaryCuspForm φ ω →
  ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (c : HeightOneSpectrum (𝓞 K) → ℕ → ℂ),
    (∀ v, v ∉ S → IsSphericalHeckeEigenformAt φ v (c v)) →
  ∀ (F : ℂ → ℂ) (E : Finset ℂ), DifferentiableOn ℂ F (↑E)ᶜ →
    (∀ s : ℂ, 1 < s.re → F s = partialLFunction K n S c s) →
    ∀ s : ℂ, s ∉ E → 1 / 2 < s.re → s.re < 1 → F s ≠ 0

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_grand_riemann_hypothesis.main := by
  intro hJS hLow hHigh K _ _ n hn φ ω hcusp S c hhecke F E hF hFL s hsE hs_ge hFs
  rcases eq_or_lt_of_le hs_ge with heq | hs_gt
  · exact heq.symm
  exfalso
  by_cases hs1 : 1 ≤ s.re
  · exact hJS K n hn φ ω hcusp S c hhecke F E hF hFL s hsE hs1 hFs
  · have hs_lt : s.re < 1 := lt_of_not_ge hs1
    by_cases hn2 : n ≤ 2
    · exact hLow K n hn hn2 φ ω hcusp S c hhecke F E hF hFL s hsE hs_gt hs_lt hFs
    · exact hHigh K n (by omega) φ ω hcusp S c hhecke F E hF hFL s hsE hs_gt hs_lt hFs

end OMA.R_wp_grand_riemann_hypothesis_R2
