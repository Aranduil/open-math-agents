-- corrects: arxiv-2002.01884
import Mathlib

/-!
# Medians of the variance-gamma, McKay Type I and generalized hyperbolic distributions

Source: https://arxiv.org/abs/2002.01884
Credit: corrected version by @pankajarm (current upstream statement and disproof by @max-otc,
pull request 106486).

Robert E. Gaunt and Milan Merkle, On bounds for the mode and median of the generalized
hyperbolic and related distributions, J. Math. Anal. Appl. 493 (2021), arXiv 2002.01884,
Conjectures 3.2, 3.3, 3.5, 3.6 and 3.7.

The problem text says: Conjectures from the source: (1) monotonicity results for the median of the
variance-gamma (VG) and McKay Type I distributions, in their parameters; (2) the tight two-sided
inequalities for these medians that follow from (1); (3) a tight lower bound for the median of the
generalized hyperbolic (GH) distribution. Prove them.

Why a corrected version. The current upstream statement bundles every clause of Conjectures 3.5
and 3.6 as printed. Conjecture 3.6 prints the lower bound
`(2m+1) φ exp(-log 2/(2m+1)) < Med(Z)`, which is false (the merged disproof), but it was meant
as the Berg-Pedersen bound `(r/λ) exp(-log 2/r) < Med(Γ(r, λ))` at shape `r = m + 1/2` and rate
`λ = 1/(2φ)`, which is `(2m+1) φ exp(-2 log 2/(2m+1))`; the factor 2 was lost in print (CydeWeys,
review issue 199331, 5 December 2026, confirmed there in comments by jwiedeman and mradon1337). The statement below has the corrected factor in that clause and in the
weaker linear clause before it, and adds item (3) of the site, which the upstream statement
leaves out.

Earlier work. Robert E. Gaunt and Frédéric Ouimet, Bounds for the median of the generalized
hyperbolic and related distributions, arXiv 2609.20212 (submitted 25 July 2026), prove all five
conjectures in this corrected form (Theorems 2.1, 2.2, 2.6, Corollaries 2.3, 2.4); written
proofs of the variance-gamma part (Conjecture 3.5), of the McKay Type I part with the corrected
factor (Conjecture 3.6) and of the generalized hyperbolic bound (Conjecture 3.7) are in the public
repository PrincipiaMathOrg/math-solutions (files
site-backup/mathdb-345410/mathdb-345410-solution.tex,
site-backup/mathdb-345411/mathdb-345411-solution.tex and
site-backup/mathdb-345412/mathdb-345412-solution.tex, all dated 12 September 2026). Scott Schubr
(Zenodo record 25722570, 28 December 2026) studies how every quantile of a normal mixture with
GIG mixing moves with the noise scale and quotes Gaunt and Ouimet for the medians. No Lean proof of these results was found. Two ingredients of the Lean proof were
already in Lean in DeepMind's PaperLib (google-deepmind/formal-papers, 4 December 2026):
`r - 1/3 < Med(Γ(r, 1))` (Probability/Distributions/GammaMedian/ChenRubin.lean,
`sub_one_third_lt_inverseRegularizedGamma_one_half`) and the strict decrease of `Med(Γ(r, 1)) - r`
(GammaMedian/BergPedersen.lean, `strictAntiOn_quantile_gammaMeasure_one_one_half_sub_self`), which
gives `Med(Γ(r, 1)) ≤ r - 1 + log 2` for `r ≥ 1`. They are proved again here without that library.
Only the Lean proof is claimed as new.

Conventions.
* `median μ` is the least `x` with `μ(-∞, x] ≥ 1/2`, as in the upstream statement.
* `gammaMeasure k λ` is Mathlib's gamma law with shape `k` and rate `λ`. `linearGamma k a b` is
  the law of `a X₁ + b X₂` for independent `X₁, X₂ ~ Γ(k, 1)`, as upstream.
* VG. `vgMedian r θ σ` is the median of `VG(r, θ, σ, 0)`, written through the gamma
  representation `θ[(√(1+κ)+1) Y₁ − (√(1+κ)−1) Y₂]`, `κ = σ²/θ²`, `Yᵢ ~ Γ(r/2, 1)`, as upstream.
* McKay Type I. `mcKayMedian m φ c` is the median of `Z_{m,c,φ}` with `b = φ(c²−1)/c`, written
  through the representation `φ(c−1)/c · Y₁ + φ(c+1)/c · Y₂`, `Yᵢ ~ Γ(m+1/2, 1)`, as upstream.
* GH. `ghMeasure lam α β δ` is `GH(lam, α, β, δ, 0)` through its normal variance-mean mixture
  representation (Barndorff-Nielsen, Kent and Sørensen 1982): the law of `β W + √W N` with
  `N ~ N(0, 1)` independent of `W ~ GIG(lam, δ, γ)`, `γ = √(α² − β²)`. The GIG law is the
  normalized measure with density proportional to `w^(lam−1) exp(−(δ²/w + γ² w)/2)` on
  `w > 0`; this avoids Bessel functions, whose role is only the normalizing constant. For
  `δ = 0` the same formula is the gamma law `Γ(lam, γ²/2)`, the variance-gamma case.
* Conjectures 3.2 and 3.3 concern the median of `Z_a = a X₁ + (2 − a) X₂`, `Xᵢ ~ Γ(r, 1)`; they
  are stated as given, in the strict form proved by Gaunt and Ouimet.

Left out: Theorem 2.7 of Gaunt and Ouimet (upper bounds for the GH median) and their
mode-median-mean inequalities, which the site does not ask for.
-/

namespace OMA.S_arxiv_2002_01884_c2

open MeasureTheory ProbabilityTheory Set Filter Topology

noncomputable def median (μ : Measure ℝ) : ℝ :=
  sInf {x : ℝ | 1 / 2 ≤ μ.real (Iic x)}

noncomputable def linearGamma (k a b : ℝ) : Measure ℝ :=
  ((gammaMeasure k 1).prod (gammaMeasure k 1)).map
    (fun p : ℝ × ℝ => a * p.1 + b * p.2)

noncomputable def vgMedian (r θ σ : ℝ) : ℝ :=
  let t := Real.sqrt (θ ^ 2 + σ ^ 2)
  median (linearGamma (r / 2) (t + θ) (θ - t))

noncomputable def mcKayMedian (m φ c : ℝ) : ℝ :=
  median (linearGamma (m + 1 / 2) (φ * (c - 1) / c) (φ * (c + 1) / c))

/-- Unnormalized GIG measure: density `w^(lam-1) exp(-(δ²/w + γ² w)/2)` on `w > 0`. -/
noncomputable def gigRaw (lam δ γ : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity
    (fun w => ENNReal.ofReal (w ^ (lam - 1) * Real.exp (-(δ ^ 2 / w + γ ^ 2 * w) / 2)))

/-- The generalized inverse Gaussian law `GIG(lam, δ, γ)`. -/
noncomputable def gigMeasure (lam δ γ : ℝ) : Measure ℝ :=
  (gigRaw lam δ γ univ)⁻¹ • gigRaw lam δ γ

/-- `GH(lam, α, β, δ, 0)`: the law of `β W + √W N`, `W ~ GIG(lam, δ, √(α² − β²))`,
`N ~ N(0, 1)` independent. -/
noncomputable def ghMeasure (lam α β δ : ℝ) : Measure ℝ :=
  ((gigMeasure lam δ (Real.sqrt (α ^ 2 - β ^ 2))).prod (gaussianReal 0 1)).map
    (fun p : ℝ × ℝ => β * p.1 + Real.sqrt p.1 * p.2)

theorem main :
    -- Conjectures 3.2 and 3.3, the median of a X₁ + (2 - a) X₂
    (∀ r : ℝ, 0 < r →
      StrictMonoOn (fun a => median (linearGamma r a (2 - a))) (Ioo 0 1) ∧
      StrictAntiOn (fun a => median (linearGamma r a (2 - a))) (Ioo 1 2) ∧
      StrictAntiOn (fun a => median (linearGamma r a (2 - a))) (Ioi 2)) ∧
    -- Conjecture 3.5, variance-gamma
    (∀ r θ : ℝ, 0 < r → 0 < θ →
      StrictAntiOn (vgMedian r θ) (Ioi 0) ∧
      Tendsto (vgMedian r θ) atTop (𝓝 (if 1 < r then (r - 1) * θ else 0)) ∧
      ∀ σ : ℝ, 0 < σ →
        vgMedian r θ σ < median (gammaMeasure (r / 2) (2 * θ)⁻¹) ∧
        max 0 ((r - 1) * θ) < vgMedian r θ σ ∧
        vgMedian r θ σ < r * θ * Real.exp (-2 / (3 * r)) ∧
        r * θ * Real.exp (-2 / (3 * r)) < (r - 2 / 3 + 2 / (9 * r)) * θ ∧
        (2 ≤ r → vgMedian r θ σ ≤ (r + 2 * Real.log 2 - 2) * θ)) ∧
    -- Conjecture 3.6, McKay Type I, with the corrected factor 2
    (∀ m φ : ℝ, -(1 / 2) < m → 0 < φ →
      StrictMonoOn (mcKayMedian m φ) (Ioi 1) ∧
      ∀ c : ℝ, 1 < c →
        let z := mcKayMedian m φ c
        let k := 2 * m + 1
        median (gammaMeasure (m + 1 / 2) (2 * φ)⁻¹) < z ∧
        z < median (gammaMeasure k φ⁻¹) ∧
        (k - 2 * Real.log 2) * φ < k * φ * Real.exp (-2 * Real.log 2 / k) ∧
        k * φ * Real.exp (-2 * Real.log 2 / k) < z ∧
        z < k * φ * Real.exp (-1 / (3 * k)) ∧
        k * φ * Real.exp (-1 / (3 * k)) < (2 * m + 2 / 3 + 1 / (18 * k)) * φ ∧
        (1 / 2 ≤ m → (2 * m + 1 / 3) * φ < z ∧ z ≤ (2 * m + Real.log 2) * φ)) ∧
    -- Conjecture 3.7, generalized hyperbolic, for δ > 0 and every lam, or δ = 0 and lam > 1/2
    (∀ lam α β δ : ℝ, 0 < β → β < α → (0 < δ ∨ (δ = 0 ∧ 1 / 2 < lam)) →
      let γ := Real.sqrt (α ^ 2 - β ^ 2)
      β / γ ^ 2 * (lam - 1 / 2 + Real.sqrt ((lam - 1 / 2) ^ 2 + δ ^ 2 * γ ^ 2)) <
        median (ghMeasure lam α β δ)) := by
  sorry

end OMA.S_arxiv_2002_01884_c2
