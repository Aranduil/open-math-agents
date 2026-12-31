import OMAStatements.S_arxiv_2002_01884_c2
import Mathlib

/-
Proof of the corrected edition arxiv-2002.01884-c2 (Gaunt and Merkle, Conjectures 3.2, 3.3, 3.5,
3.6 with the factor 2 corrected, and 3.7). The results were first proved on paper by Gaunt and
Ouimet, arXiv 2609.20212 (September 2026); this Lean proof follows its own routes where noted.
The gamma median bounds of piece F are Berg and Pedersen (Methods Appl. Anal. 13, 2006) and Chen
and Rubin (Statist. Probab. Lett. 4, 1986), formalized through elementary arguments; ingredient A1
is Bock, Diaconis, Huffer and Perlman (1987), proved here by an integration by parts. Piece E (the
generalized hyperbolic bound) avoids Bessel functions: a three-term recurrence and a strict
Cauchy-Schwarz inequality for the integrals of w^(c-1) exp(-(A w + B/w)/2), then Fubini.
-/

namespace OMA.P_arxiv_2002_01884_c2

open OMA.S_arxiv_2002_01884_c2
open MeasureTheory ProbabilityTheory Set Filter Topology

/-! ## Shared median lemmas (lane 1, proved). -/

section
variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

lemma medianSet_nonempty : {x : ℝ | 1 / 2 ≤ μ.real (Iic x)}.Nonempty := by
  have h := (tendsto_cdf_atTop μ).eventually (eventually_ge_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
  obtain ⟨x, hx⟩ := h.exists
  exact ⟨x, by simpa [cdf_eq_real] using hx⟩

lemma medianSet_bddBelow : BddBelow {x : ℝ | 1 / 2 ≤ μ.real (Iic x)} := by
  have h := (tendsto_cdf_atBot μ).eventually (eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  obtain ⟨b, hb⟩ := eventually_atBot.1 h
  refine ⟨b, fun x hx => ?_⟩
  by_contra hlt
  push Not at hlt
  have := hb x hlt.le
  rw [cdf_eq_real] at this
  simp only [mem_ofPred_eq] at hx
  linarith

lemma cdf_mono {x y : ℝ} (h : x ≤ y) : μ.real (Iic x) ≤ μ.real (Iic y) :=
  measureReal_mono (Iic_subset_Iic.2 h)

/-- The cdf at the median is at least `1/2` (right continuity). -/
lemma half_le_cdf_median : 1 / 2 ≤ μ.real (Iic (median μ)) := by
  have hne := medianSet_nonempty μ
  have hbdd := medianSet_bddBelow μ
  rw [← cdf_eq_real]
  have hc := (cdf μ).right_continuous (median μ)
  refine ge_of_tendsto (hc.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)) ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt hne (show median μ < x from hx)
  rw [cdf_eq_real]
  exact le_trans hy (cdf_mono μ hyx.le)

lemma median_le_of_half_le {t : ℝ} (h : 1 / 2 ≤ μ.real (Iic t)) : median μ ≤ t :=
  csInf_le (medianSet_bddBelow μ) h

lemma lt_median_of_lt_half {t : ℝ} (h : μ.real (Iic t) < 1 / 2) : t < median μ := by
  by_contra hle
  push Not at hle
  have := le_trans (half_le_cdf_median μ) (cdf_mono μ hle)
  linarith

/-- Strict upper comparison needs no atom at `t`. -/
lemma median_lt_of_half_lt {t : ℝ} (ht : μ {t} = 0) (h : 1 / 2 < μ.real (Iic t)) :
    median μ < t := by
  by_contra hle
  push Not at hle
  have hIic : μ.real (Iic t) ≤ μ.real (Iio t) := by
    have : Iic t = Iio t ∪ {t} := Iio_union_right.symm
    rw [this]
    refine (measureReal_union_le _ _).trans ?_
    simp [Measure.real, ht]
  have hsmall : ∀ n : ℕ, μ (Iic (t - 1 / ((n : ℝ) + 1))) ≤ ENNReal.ofReal (1 / 2) := by
    intro n
    have hx : t - 1 / ((n : ℝ) + 1) < median μ := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have hlt : μ.real (Iic (t - 1 / ((n : ℝ) + 1))) < 1 / 2 := by
      by_contra hc
      push Not at hc
      have := median_le_of_half_le μ hc
      linarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal hlt.le
  have hU : Iio t = ⋃ n : ℕ, Iic (t - 1 / ((n : ℝ) + 1)) := by
    ext x
    simp only [mem_Iio, mem_iUnion, mem_Iic]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
      exact ⟨n, by linarith⟩
    · rintro ⟨n, hn⟩
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hmono : Monotone fun n : ℕ => Iic (t - 1 / ((n : ℝ) + 1)) := by
    intro a b hab
    apply Iic_subset_Iic.2
    have : (1 : ℝ) / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
    linarith
  have hlim := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [← hU] at hlim
  have hle2 : μ (Iio t) ≤ ENNReal.ofReal (1 / 2) := le_of_tendsto' hlim hsmall
  have : μ.real (Iio t) ≤ 1 / 2 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle2
    rwa [ENNReal.toReal_ofReal (by norm_num)] at this
  linarith

lemma median_eq_of {t : ℝ} (h1 : 1 / 2 ≤ μ.real (Iic t)) (h2 : ∀ x < t, μ.real (Iic x) < 1 / 2) :
    median μ = t :=
  le_antisymm (median_le_of_half_le μ h1) (le_of_forall_lt fun x hx => lt_median_of_lt_half μ (h2 x hx))

end

/-- Convergence of medians, from the cdf on both sides of the limit point. -/
lemma tendsto_median {ι : Type*} {l : Filter ι} (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (m : ℝ)
    (h : ∀ ε > 0, ∀ᶠ i in l, (μ i).real (Iic (m - ε)) < 1 / 2 ∧ 1 / 2 ≤ (μ i).real (Iic (m + ε))) :
    Tendsto (fun i => median (μ i)) l (𝓝 m) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h (ε / 2) (by linarith)] with i hi
  have h1 := lt_median_of_lt_half (μ i) hi.1
  have h2 := median_le_of_half_le (μ i) hi.2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The same from convergence of the cdfs at the points `m ± ε` to a limit law whose cdf crosses
`1/2` strictly at `m`. -/
lemma tendsto_median_of_tendsto_cdf {ι : Type*} {l : Filter ι} (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (ν : Measure ℝ) (m : ℝ)
    (hlim : ∀ ε > 0, Tendsto (fun i => (μ i).real (Iic (m - ε))) l (𝓝 (ν.real (Iic (m - ε)))) ∧
      Tendsto (fun i => (μ i).real (Iic (m + ε))) l (𝓝 (ν.real (Iic (m + ε)))))
    (hm : ∀ ε > 0, ν.real (Iic (m - ε)) < 1 / 2 ∧ 1 / 2 < ν.real (Iic (m + ε))) :
    Tendsto (fun i => median (μ i)) l (𝓝 m) := by
  refine tendsto_median μ m fun ε hε => ?_
  have h1 := ((hlim ε hε).1.eventually (eventually_lt_nhds (hm ε hε).1))
  have h2 := ((hlim ε hε).2.eventually (eventually_gt_nhds (hm ε hε).2))
  filter_upwards [h1, h2] with i hi1 hi2
  exact ⟨hi1, hi2.le⟩




/-- Unnormalized gamma density with rate one, put to zero at `0` too. -/
noncomputable def a3gq (k x : ℝ) : ENNReal :=
  ENNReal.ofReal (if 0 < x then x ^ (k - 1) * Real.exp (-x) else 0)

/-- Unnormalized symmetric beta density. -/
noncomputable def a3bq (k u : ℝ) : ENNReal :=
  ENNReal.ofReal (if 0 < u ∧ u < 1 then u ^ (k - 1) * (1 - u) ^ (k - 1) else 0)

lemma a3_measurable_gq (k : ℝ) : Measurable (a3gq k) := by
  unfold a3gq
  exact (Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const).ennreal_ofReal

lemma a3_measurable_bq (k : ℝ) : Measurable (a3bq k) := by
  unfold a3bq
  exact (Measurable.ite (measurableSet_Ioi.inter measurableSet_Iio) (by fun_prop)
    measurable_const).ennreal_ofReal

lemma a3_gq_eq_zero {k x : ℝ} (hx : x ≤ 0) : a3gq k x = 0 := by
  simp [a3gq, not_lt.2 hx]

lemma a3_lintegral_scale (f : ℝ → ENNReal) {a : ℝ} (ha : a ≠ 0) :
    ∫⁻ x, f x = ENNReal.ofReal |a| * ∫⁻ u, f (a * u) := by
  conv_lhs => rw [← Real.smul_map_volume_mul_left ha]
  rw [lintegral_smul_measure]
  congr 1
  exact lintegral_map_equiv f (Homeomorph.mulLeft₀ a ha).toMeasurableEquiv

lemma a3_density_identity (k : ℝ) {s : ℝ} (hs : 0 < s) (u : ℝ) :
    ENNReal.ofReal s * (a3gq k (s * u) * a3gq k (s - s * u)) = a3gq (2 * k) s * a3bq k u := by
  rcases le_or_gt u 0 with hu | hu
  · have : s * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.le hu
    simp [a3_gq_eq_zero this, a3bq, not_lt.2 hu]
  rcases le_or_gt 1 u with hu1 | hu1
  · have : s - s * u ≤ 0 := by nlinarith
    simp [a3_gq_eq_zero this, a3bq, not_lt.2 hu1]
  have h1 : 0 < s * u := mul_pos hs hu
  have h2 : 0 < s - s * u := by nlinarith
  simp only [a3gq, a3bq, if_pos h1, if_pos h2, if_pos hs, if_pos (And.intro hu hu1)]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hs.le,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have e1 : (s * u) ^ (k - 1) = s ^ (k - 1) * u ^ (k - 1) := Real.mul_rpow hs.le hu.le
  have e2 : (s - s * u) ^ (k - 1) = s ^ (k - 1) * (1 - u) ^ (k - 1) := by
    rw [show s - s * u = s * (1 - u) by ring]; exact Real.mul_rpow hs.le (by linarith)
  have e3 : s ^ (2 * k - 1) = s * s ^ (k - 1) * s ^ (k - 1) := by
    rw [show 2 * k - 1 = 1 + (k - 1) + (k - 1) by ring, Real.rpow_add hs, Real.rpow_add hs,
      Real.rpow_one]
  have e4 : Real.exp (-s) = Real.exp (-(s * u)) * Real.exp (-(s - s * u)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e1, e2, e3, e4]; ring

/-- The change of variables `(x, y) ↦ (x + y, x / (x + y))` for unnormalized gamma densities. -/
lemma a3_lintegral_betaGamma (k : ℝ) (h : ℝ × ℝ → ENNReal) (hh : Measurable h) :
    ∫⁻ p, h (p.1 + p.2, p.1 / (p.1 + p.2)) ∂((volume.withDensity (a3gq k)).prod
        (volume.withDensity (a3gq k))) =
      ∫⁻ p, h p ∂((volume.withDensity (a3gq (2 * k))).prod (volume.withDensity (a3bq k))) := by
  have hg := a3_measurable_gq k
  have hg2 := a3_measurable_gq (2 * k)
  have hb := a3_measurable_bq k
  rw [prod_withDensity hg hg, prod_withDensity (a3_measurable_gq (2 * k)) (a3_measurable_bq k),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hh]
  rw [lintegral_prod _ (by fun_prop), lintegral_prod _ (by fun_prop)]
  simp only [Pi.mul_apply]
  -- inner translation y ↦ s = x + y
  have step1 : ∀ x : ℝ, ∫⁻ y, a3gq k x * a3gq k y * h (x + y, x / (x + y)) =
      ∫⁻ s, a3gq k x * a3gq k (s - x) * h (s, x / s) := by
    intro x
    rw [← lintegral_add_right_eq_self (fun s => a3gq k x * a3gq k (s - x) * h (s, x / s)) x]
    congr 1; funext y
    simp only [add_comm y x, add_sub_cancel_left]
  simp_rw [step1]
  rw [lintegral_lintegral_swap (by
    apply Measurable.aemeasurable
    have : Measurable (fun p : ℝ × ℝ => h (p.2, p.1 / p.2)) := hh.comp (by fun_prop)
    exact ((hg.comp measurable_fst).mul (hg.comp (measurable_snd.sub measurable_fst))).mul this)]
  congr 1; funext s
  rcases le_or_gt s 0 with hs | hs
  · have z1 : ∀ x, a3gq k x * a3gq k (s - x) = 0 := by
      intro x
      rcases le_or_gt x 0 with hx | hx
      · simp [a3_gq_eq_zero hx]
      · simp [a3_gq_eq_zero (show s - x ≤ 0 by linarith)]
    simp [z1, a3_gq_eq_zero (k := 2 * k) hs]
  rw [a3_lintegral_scale _ hs.ne', abs_of_pos hs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1; funext u
  rw [mul_div_cancel_left₀ u hs.ne', ← mul_assoc, a3_density_identity k hs u]

/-- The unnormalized beta-gamma law. -/
lemma a3_map_betaGamma_raw (k : ℝ) :
    ((volume.withDensity (a3gq k)).prod (volume.withDensity (a3gq k))).map
        (fun p : ℝ × ℝ => (p.1 + p.2, p.1 / (p.1 + p.2))) =
      (volume.withDensity (a3gq (2 * k))).prod (volume.withDensity (a3bq k)) := by
  have hF : Measurable (fun p : ℝ × ℝ => (p.1 + p.2, p.1 / (p.1 + p.2))) := by fun_prop
  ext S hS
  rw [← lintegral_indicator_one hS, ← lintegral_indicator_one hS, lintegral_map
    (measurable_one.indicator hS) hF]
  exact a3_lintegral_betaGamma k _ (measurable_one.indicator hS)

lemma a3_gammaMeasure_eq {k : ℝ} (hk : 0 < k) :
    gammaMeasure k 1 = ENNReal.ofReal (1 / Real.Gamma k) • volume.withDensity (a3gq k) := by
  rw [← withDensity_smul _ (a3_measurable_gq k), gammaMeasure]
  refine withDensity_congr_ae ?_
  have : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    simp [ae_iff, measure_singleton]
  filter_upwards [this] with x hx
  simp only [gammaPDF, gammaPDFReal, a3gq, Pi.smul_apply, smul_eq_mul]
  rcases lt_or_gt_of_ne hx with h | h
  · simp [not_le.2 h, not_lt.2 h.le]
  · rw [if_pos h.le, if_pos h, ← ENNReal.ofReal_mul (by
      have := Real.Gamma_pos_of_pos hk; positivity)]
    congr 1; simp; ring

lemma a3_betaMeasure_eq {k : ℝ} (hk : 0 < k) :
    betaMeasure k k = ENNReal.ofReal (1 / beta k k) • volume.withDensity (a3bq k) := by
  rw [← withDensity_smul _ (a3_measurable_bq k), betaMeasure]
  congr 1; funext u
  simp only [betaPDF, betaPDFReal, a3bq, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · rw [← ENNReal.ofReal_mul (by have := beta_pos hk hk; positivity)]
    congr 1; ring
  · simp

/-- Ingredient A3 (beta-gamma algebra): for independent `X₁, X₂ ~ Γ(k, 1)`, the pair
`(X₁ + X₂, X₁ / (X₁ + X₂))` has law `Γ(2k, 1) ⊗ Beta(k, k)`. -/
theorem A3_betaGamma (k : ℝ) (hk : 0 < k) :
    ((gammaMeasure k 1).prod (gammaMeasure k 1)).map
        (fun p : ℝ × ℝ => (p.1 + p.2, p.1 / (p.1 + p.2))) =
      (gammaMeasure (2 * k) 1).prod (betaMeasure k k) := by
  rw [a3_gammaMeasure_eq hk, a3_gammaMeasure_eq (by linarith : 0 < 2 * k), a3_betaMeasure_eq hk, Measure.prod_smul_left,
    Measure.prod_smul_right, Measure.prod_smul_left, Measure.prod_smul_right, Measure.map_smul,
    Measure.map_smul, a3_map_betaGamma_raw, smul_smul, smul_smul]
  congr 1
  have hG := Real.Gamma_pos_of_pos hk
  have hG2 := Real.Gamma_pos_of_pos (by linarith : 0 < 2 * k)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [beta, show k + k = 2 * k by ring]
  field_simp



/-! Ingredient A1 (lane 2), using `A3_betaGamma`. -/

namespace A1aux

/-- The mixing weight `a x + (1 - a)(1 - x)`. -/
noncomputable def wt (a x : ℝ) : ℝ := a * x + (1 - a) * (1 - x)

lemma wt_lower {a x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    min a (1 - a) ≤ wt a x := by
  unfold wt
  rcases hx with ⟨h0, h1⟩
  rcases le_total a (1 - a) with h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h]; nlinarith

lemma wt_upper {a x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    wt a x ≤ max a (1 - a) := by
  unfold wt
  rcases hx with ⟨h0, h1⟩
  rcases le_total a (1 - a) with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith

lemma wt_pos {a x : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hx : x ∈ Icc (0 : ℝ) 1) : 0 < wt a x :=
  lt_of_lt_of_le (lt_min ha0 (by linarith)) (wt_lower hx)

lemma betaPDFReal_nonneg' (r x : ℝ) (hr : 0 < r) : 0 ≤ betaPDFReal r r x := by
  unfold betaPDFReal
  split_ifs with h
  · have := beta_pos hr hr
    have h1 : 0 < x := h.1
    have h2 : 0 < 1 - x := by linarith [h.2]
    positivity
  · exact le_refl _

lemma integrable_betaPDFReal (r : ℝ) (hr : 0 < r) : Integrable (betaPDFReal r r) := by
  have h := integrable_toReal_of_lintegral_ne_top (μ := volume) (f := betaPDF r r)
    (by unfold betaPDF; fun_prop) (by rw [lintegral_betaPDF_eq_one hr hr]; exact ENNReal.one_ne_top)
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [betaPDF]
  exact ENNReal.toReal_ofReal (betaPDFReal_nonneg' r x hr)

/-- `betaPDFReal` times a function continuous on `[0, 1]` is integrable on `[0, 1]`. -/
lemma integrableOn_beta_mul (r : ℝ) (hr : 0 < r) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    IntegrableOn (fun x => betaPDFReal r r x * g x) (Icc 0 1) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine Integrable.mul_bdd (c := C) (integrable_betaPDFReal r hr).integrableOn
    (hg.aestronglyMeasurable measurableSet_Icc) ?_
  exact (ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun x hx => hC x hx)

section sign

variable (r t a : ℝ)

/-- `x^r (1-x)^r w^(-2r) e^(-t/w) / B(r,r)`. -/
noncomputable def Phi (x : ℝ) : ℝ :=
  x ^ r * (1 - x) ^ r * wt a x ^ (-(2 * r)) * Real.exp (-t / wt a x) / beta r r

/-- The weight `w^(-2r) e^(-t/w)` (times `betaPDFReal` it is `ν`). -/
noncomputable def E0 (x : ℝ) : ℝ := wt a x ^ (-(2 * r)) * Real.exp (-t / wt a x)

/-- `D = a(1-a)(2x-1)/w`. -/
noncomputable def Dd (x : ℝ) : ℝ := a * (1 - a) * (2 * x - 1) / wt a x

noncomputable def lam : ℝ := t * (1 - 2 * a) / (a * (1 - a))

noncomputable def h0 : ℝ := (1 - 2 * a) * (r - t)

noncomputable def mm : ℝ := 2 * r + lam t a * (1 - 2 * a)

noncomputable def Qq (x : ℝ) : ℝ := h0 r t a - mm r t a * Dd a x + lam t a * Dd a x ^ 2

variable {r t a}

lemma hasDerivAt_Phi (hr : 0 < r) (ha0 : 0 < a) (ha1 : a < 1) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (Phi r t a) (betaPDFReal r r x * E0 r t a x * Qq r t a x) x := by
  obtain ⟨hx0, hx1⟩ := hx
  have hw : 0 < wt a x := wt_pos ha0 ha1 ⟨hx0.le, hx1.le⟩
  have hb : 0 < beta r r := beta_pos hr hr
  have h1x : 0 < 1 - x := by linarith
  have dw : HasDerivAt (fun y => wt a y) (2 * a - 1) x := by
    have : HasDerivAt (fun y => a * y + (1 - a) * (1 - y)) (a * 1 + (1 - a) * (0 - 1)) x :=
      ((hasDerivAt_id x).const_mul a).add (((hasDerivAt_const x (1 : ℝ)).sub
        (hasDerivAt_id x)).const_mul (1 - a))
    exact this.congr_deriv (by ring)
  have d1 : HasDerivAt (fun y => y ^ r) (r * x ^ (r - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
  have d2 : HasDerivAt (fun y => (1 - y) ^ r) ((0 - 1) * r * (1 - x) ^ (r - 1)) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).rpow_const (Or.inl h1x.ne')
  have d3 : HasDerivAt (fun y => wt a y ^ (-(2 * r)))
      ((2 * a - 1) * (-(2 * r)) * wt a x ^ (-(2 * r) - 1)) x :=
    dw.rpow_const (Or.inl hw.ne')
  have d4 : HasDerivAt (fun y => Real.exp (-t / wt a y))
      (Real.exp (-t / wt a x) * (-t * (-(2 * a - 1) / wt a x ^ 2))) x := by
    have : HasDerivAt (fun y => -t * (wt a y)⁻¹) (-t * (-(2 * a - 1) / wt a x ^ 2)) x :=
      (dw.inv hw.ne').const_mul (-t)
    have h' := this.exp
    convert h' using 1 <;> simp [div_eq_mul_inv]
  have hall := (((d1.mul d2).mul d3).mul d4).div_const (beta r r)
  refine HasDerivAt.congr_deriv (f := Phi r t a) hall ?_
  simp only [Pi.mul_apply]
  -- algebra
  have eA : x ^ r = x ^ (r - 1) * x := by
    rw [Real.rpow_sub_one hx0.ne', div_mul_cancel₀ _ hx0.ne']
  have eB : (1 - x) ^ r = (1 - x) ^ (r - 1) * (1 - x) := by
    rw [Real.rpow_sub_one h1x.ne', div_mul_cancel₀ _ h1x.ne']
  have eW : wt a x ^ (-(2 * r) - 1) = wt a x ^ (-(2 * r)) / wt a x := Real.rpow_sub_one hw.ne' _
  rw [eA, eB, eW]
  simp only [betaPDFReal, if_pos (And.intro hx0 hx1), E0, Qq, Dd, lam, h0, mm]
  have hwx : wt a x = a * x + (1 - a) * (1 - x) := rfl
  have ha' : 0 < 1 - a := by linarith
  field_simp
  rw [hwx]
  ring

end sign


section sign2

variable {r t a : ℝ}

lemma contOn_wt (a : ℝ) : Continuous (fun x => wt a x) := by unfold wt; fun_prop

lemma contOn_E0 (ha0 : 0 < a) (ha1 : a < 1) : ContinuousOn (E0 r t a) (Icc 0 1) := by
  have hw : ∀ x ∈ Icc (0 : ℝ) 1, wt a x ≠ 0 := fun x hx => (wt_pos ha0 ha1 hx).ne'
  unfold E0
  refine ContinuousOn.mul ((contOn_wt a).continuousOn.rpow_const fun x hx => Or.inl (hw x hx)) ?_
  exact Real.continuous_exp.comp_continuousOn
    (continuousOn_const.div (contOn_wt a).continuousOn hw)

lemma contOn_Dd (ha0 : 0 < a) (ha1 : a < 1) : ContinuousOn (Dd a) (Icc 0 1) := by
  have hw : ∀ x ∈ Icc (0 : ℝ) 1, wt a x ≠ 0 := fun x hx => (wt_pos ha0 ha1 hx).ne'
  unfold Dd
  exact (by fun_prop : Continuous fun x : ℝ => a * (1 - a) * (2 * x - 1)).continuousOn.div
    (contOn_wt a).continuousOn hw

lemma contOn_Qq (ha0 : 0 < a) (ha1 : a < 1) : ContinuousOn (Qq r t a) (Icc 0 1) := by
  unfold Qq
  have h := contOn_Dd ha0 ha1
  exact (continuousOn_const.sub (continuousOn_const.mul h)).add (continuousOn_const.mul (h.pow 2))

lemma contOn_Phi (hr : 0 < r) (ha0 : 0 < a) (ha1 : a < 1) : ContinuousOn (Phi r t a) (Icc 0 1) := by
  have h1 : Continuous fun x : ℝ => x ^ r := Real.continuous_rpow_const hr.le
  have h2 : Continuous fun x : ℝ => (1 - x) ^ r :=
    (Real.continuous_rpow_const hr.le).comp (continuous_const.sub continuous_id)
  have h3 := contOn_E0 (r := r) (t := t) ha0 ha1
  have e : Phi r t a = fun x => x ^ r * (1 - x) ^ r * E0 r t a x / beta r r := by
    funext x; simp only [Phi, E0]; ring
  rw [e]
  exact (((h1.mul h2).continuousOn).mul h3).div_const _

lemma integral_nuQ (hr : 0 < r) (ha0 : 0 < a) (ha1 : a < 1) :
    ∫ x in Ioo (0 : ℝ) 1, betaPDFReal r r x * E0 r t a x * Qq r t a x = 0 := by
  have hint : IntegrableOn (fun x => betaPDFReal r r x * (E0 r t a x * Qq r t a x)) (Icc 0 1) :=
    integrableOn_beta_mul r hr ((contOn_E0 ha0 ha1).mul (contOn_Qq ha0 ha1))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (contOn_Phi (t := t) hr ha0 ha1) (fun x hx => hasDerivAt_Phi (t := t) hr ha0 ha1 hx)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
      ((hint.mono_set Ioc_subset_Icc_self).congr_fun (fun x _ => by ring) measurableSet_Ioc))
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hftc
  rw [hftc]
  simp [Phi, Real.zero_rpow hr.ne']

/-- The sign lemma: for `1/2 < a < 1` and `0 < t ≤ r`, `∫ ν (2x - 1)/w < 0`. -/
lemma sign_neg (hr : 0 < r) (ht : 0 < t) (htr : t ≤ r) (ha0 : 1 / 2 < a) (ha1 : a < 1) :
    ∫ x in Ioo (0 : ℝ) 1, betaPDFReal r r x * E0 r t a x * ((2 * x - 1) / wt a x) < 0 := by
  have ha0' : 0 < a := by linarith
  have hb : 0 < 1 - a := by linarith
  have iE : IntegrableOn (fun x => betaPDFReal r r x * E0 r t a x) (Ioo 0 1) :=
    (integrableOn_beta_mul r hr (contOn_E0 (r := r) (t := t) ha0' ha1)).mono_set Ioo_subset_Icc_self
  have iD : IntegrableOn (fun x => betaPDFReal r r x * E0 r t a x * Dd a x) (Ioo 0 1) :=
    ((integrableOn_beta_mul r hr ((contOn_E0 (r := r) (t := t) ha0' ha1).mul (contOn_Dd ha0' ha1))).mono_set
      Ioo_subset_Icc_self).congr_fun (fun x _ => by simp only [Pi.mul_apply]; ring) measurableSet_Ioo
  have iD2 : IntegrableOn (fun x => betaPDFReal r r x * E0 r t a x * Dd a x ^ 2) (Ioo 0 1) :=
    ((integrableOn_beta_mul r hr ((contOn_E0 (r := r) (t := t) ha0' ha1).mul ((contOn_Dd ha0' ha1).pow 2))).mono_set
      Ioo_subset_Icc_self).congr_fun (fun x _ => by simp only [Pi.mul_apply, Pi.pow_apply]; ring) measurableSet_Ioo
  set I0 := ∫ x in Ioo (0 : ℝ) 1, betaPDFReal r r x * E0 r t a x
  set I1 := ∫ x in Ioo (0 : ℝ) 1, betaPDFReal r r x * E0 r t a x * Dd a x
  set I2 := ∫ x in Ioo (0 : ℝ) 1, betaPDFReal r r x * E0 r t a x * Dd a x ^ 2
  have hid : h0 r t a * I0 - mm r t a * I1 + lam t a * I2 = 0 := by
    have e : (fun x => betaPDFReal r r x * E0 r t a x * Qq r t a x) = fun x =>
        h0 r t a * (betaPDFReal r r x * E0 r t a x) -
          mm r t a * (betaPDFReal r r x * E0 r t a x * Dd a x) +
          lam t a * (betaPDFReal r r x * E0 r t a x * Dd a x ^ 2) := by
      funext x; simp only [Qq]; ring
    have h := integral_nuQ (t := t) hr ha0' ha1
    rw [e, integral_add ?_ ?_, integral_sub ?_ ?_, integral_const_mul, integral_const_mul,
      integral_const_mul] at h
    · exact h
    · exact iE.const_mul _
    · exact iD.const_mul _
    · exact (iE.const_mul _).sub (iD.const_mul _)
    · exact iD2.const_mul _
  have hpos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < betaPDFReal r r x * E0 r t a x := fun x hx => by
    have hw := wt_pos ha0' ha1 ⟨hx.1.le, hx.2.le⟩
    exact mul_pos (betaPDFReal_pos hx.1 hx.2 hr hr)
      (mul_pos (Real.rpow_pos_of_pos hw _) (Real.exp_pos _))
  have hI0 : 0 ≤ I0 := setIntegral_nonneg measurableSet_Ioo fun x hx => (hpos x hx).le
  have hI2 : 0 < I2 := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx =>
        mul_nonneg (hpos x hx).le (sq_nonneg _))) iD2]
    refine lt_of_lt_of_le ?_ (measure_mono (s := Ioo (0 : ℝ) (1 / 2)) fun x hx => ⟨?_, ?_⟩)
    · rw [Real.volume_Ioo]; norm_num
    · have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
      have hw := wt_pos ha0' ha1 ⟨hx'.1.le, hx'.2.le⟩
      have hD : Dd a x ≠ 0 := by
        unfold Dd
        have : 2 * x - 1 ≠ 0 := by linarith [hx.2]
        positivity
      exact (mul_pos (hpos x hx') (by positivity)).ne'
    · exact ⟨hx.1, by linarith [hx.2]⟩
  have hlam : lam t a < 0 := by
    unfold lam
    have : t * (1 - 2 * a) < 0 := mul_neg_of_pos_of_neg ht (by linarith)
    exact div_neg_of_neg_of_pos this (mul_pos ha0' hb)
  have hh0 : h0 r t a ≤ 0 := by
    unfold h0; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hmm : 0 < mm r t a := by
    unfold mm
    have : 0 ≤ lam t a * (1 - 2 * a) := mul_nonneg_of_nonpos_of_nonpos hlam.le (by linarith)
    linarith
  have hI1 : I1 < 0 := by nlinarith
  have e1 : I1 = a * (1 - a) *
      ∫ x in Ioo (0 : ℝ) 1, betaPDFReal r r x * E0 r t a x * ((2 * x - 1) / wt a x) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
    simp only [Dd]; ring
  rw [e1] at hI1
  have hab : 0 < a * (1 - a) := mul_pos ha0' hb
  by_contra hcon
  push Not at hcon
  nlinarith [mul_nonneg hab.le hcon]

end sign2


section deriv

/-- The gamma cdf with rate one. -/
noncomputable def Gc (k y : ℝ) : ℝ := (gammaMeasure k 1).real (Iic y)

lemma gammaPDFReal_contAt {k y : ℝ} (hy : 0 < y) : ContinuousAt (gammaPDFReal k 1) y := by
  have e : (fun x => 1 ^ k / Real.Gamma k * x ^ (k - 1) * Real.exp (-(1 * x))) =ᶠ[𝓝 y]
      gammaPDFReal k 1 := by
    filter_upwards [lt_mem_nhds hy] with x hx
    simp only [gammaPDFReal, if_pos hx.le]
  refine ContinuousAt.congr ?_ e
  exact ((continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl hy.ne'))).mul
    (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul continuousAt_id).neg))

lemma integrable_gammaPDFReal {k : ℝ} (hk : 0 < k) : Integrable (gammaPDFReal k 1) := by
  have h := integrable_toReal_of_lintegral_ne_top (μ := volume) (f := gammaPDF k 1)
    (by unfold gammaPDF; fun_prop)
    (by rw [lintegral_gammaPDF_eq_one hk one_pos]; exact ENNReal.one_ne_top)
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [gammaPDF]
  exact ENNReal.toReal_ofReal (gammaPDFReal_nonneg hk one_pos x)

lemma Gc_hasDerivAt {k y : ℝ} (hk : 0 < k) (hy : 0 < y) :
    HasDerivAt (Gc k) (gammaPDFReal k 1 y) y := by
  have := isProbabilityMeasure_gammaMeasure hk one_pos
  have hi := integrable_gammaPDFReal hk
  have e : Gc k = fun z => Gc k 0 + ∫ x in (0 : ℝ)..z, gammaPDFReal k 1 x := by
    funext z
    simp only [Gc, ← cdf_eq_real, cdf_gammaMeasure_eq_integral hk one_pos]
    rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
    ring
  rw [e]
  exact (intervalIntegral.integral_hasDerivAt_right hi.intervalIntegrable
    (stronglyMeasurable_gammaPDFReal k 1).stronglyMeasurableAtFilter
    (gammaPDFReal_contAt hy)).const_add _

lemma Gc_nonneg (k y : ℝ) : 0 ≤ Gc k y := measureReal_nonneg

lemma Gc_le_one {k : ℝ} (hk : 0 < k) (y : ℝ) : Gc k y ≤ 1 := by
  have := isProbabilityMeasure_gammaMeasure hk one_pos
  exact measureReal_le_one

lemma Gc_mono {k : ℝ} (hk : 0 < k) {y z : ℝ} (h : y ≤ z) : Gc k y ≤ Gc k z := by
  have := isProbabilityMeasure_gammaMeasure hk one_pos
  exact measureReal_mono (Iic_subset_Iic.2 h)

variable {r t : ℝ}

/-- `F a = ∫₀¹ β(x) G_{2r}(t / w_a(x)) dx`. -/
noncomputable def FF (r t a : ℝ) : ℝ :=
  ∫ x in Ioo (0 : ℝ) 1, betaPDFReal r r x * Gc (2 * r) (t / wt a x)

noncomputable def FF' (r t a x : ℝ) : ℝ :=
  betaPDFReal r r x * (gammaPDFReal (2 * r) 1 (t / wt a x) * (-(t * (2 * x - 1)) / wt a x ^ 2))

lemma hasDerivAt_wt (a x : ℝ) : HasDerivAt (fun a => wt a x) (2 * x - 1) a := by
  have : HasDerivAt (fun a => a * x + (1 - a) * (1 - x)) (1 * x + (0 - 1) * (1 - x)) a :=
    ((hasDerivAt_id a).mul_const x).add (((hasDerivAt_const a (1 : ℝ)).sub
      (hasDerivAt_id a)).mul_const (1 - x))
  exact this.congr_deriv (by ring)

lemma FF_hasDerivAt (hr : 0 < r) (ht : 0 < t) {a0 : ℝ} (ha0 : 0 < a0) (ha1 : a0 < 1) :
    HasDerivAt (FF r t) (∫ x in Ioo (0 : ℝ) 1, FF' r t a0 x) a0 := by
  set δ := min a0 (1 - a0) / 2 with hδ
  have hδ0 : 0 < δ := by have := lt_min ha0 (by linarith : (0:ℝ) < 1 - a0); positivity
  have hδa : δ ≤ a0 / 2 := by rw [hδ]; linarith [min_le_left a0 (1 - a0)]
  have hδb : δ ≤ (1 - a0) / 2 := by rw [hδ]; linarith [min_le_right a0 (1 - a0)]
  set s := Ioo (a0 - δ) (a0 + δ)
  have hs : s ∈ 𝓝 a0 := Ioo_mem_nhds (by linarith) (by linarith)
  -- bounds on the weight for a ∈ s and x ∈ [0,1]
  have hwlow : ∀ a ∈ s, ∀ x ∈ Icc (0 : ℝ) 1, δ ≤ wt a x := fun a ha x hx => by
    have h1 : δ ≤ min a (1 - a) := le_min (by linarith [ha.1]) (by linarith [ha.2])
    exact h1.trans (wt_lower hx)
  have hwup : ∀ a ∈ s, ∀ x ∈ Icc (0 : ℝ) 1, wt a x ≤ 1 := fun a ha x hx => by
    have := wt_upper (a := a) hx
    exact this.trans (max_le (by linarith [ha.2]) (by linarith [ha.1]))
  -- bound for the gamma density on [t, t/δ]
  have hgc : ContinuousOn (gammaPDFReal (2 * r) 1) (Icc t (t / δ)) := fun y hy =>
    (gammaPDFReal_contAt (lt_of_lt_of_le ht hy.1)).continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := t) (b := t / δ)).exists_bound_of_continuousOn hgc
  have hβi := integrable_betaPDFReal r hr
  have hmeasG : Measurable (Gc (2 * r)) :=
    Monotone.measurable fun y z h => Gc_mono (by linarith) h
  have hwm : ∀ a, Measurable fun x => wt a x := fun a => by unfold wt; fun_prop
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun x =>
      betaPDFReal r r x * (M * (t / δ ^ 2))) hs ?_ ?_ ?_ ?_ ?_ ?_).2
  · refine Eventually.of_forall fun a => ?_
    exact ((measurable_betaPDFReal r r).mul (hmeasG.comp
      (measurable_const.div (hwm a)))).aestronglyMeasurable
  · refine Integrable.mul_bdd (c := 1) hβi.integrableOn ?_ (ae_of_all _ fun x => ?_)
    · exact (hmeasG.comp (measurable_const.div (hwm a0))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (Gc_nonneg _ _)]; exact Gc_le_one (by linarith) _
  · unfold FF'
    exact ((measurable_betaPDFReal r r).mul (((measurable_gammaPDFReal _ _).comp
      (measurable_const.div (hwm a0))).mul ((by fun_prop : Measurable fun x : ℝ =>
        -(t * (2 * x - 1))).div ((hwm a0).pow_const 2)))).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx a ha => ?_)
    have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
    have hw1 := hwlow a ha x hx'
    have hw2 := hwup a ha x hx'
    have hwpos : 0 < wt a x := by linarith
    have hy : t / wt a x ∈ Icc t (t / δ) := ⟨by
      rw [le_div_iff₀ hwpos]; nlinarith, div_le_div_of_nonneg_left ht.le hδ0 hw1⟩
    have hg := hM _ hy
    have hβ := betaPDFReal_nonneg' r x hr
    have h2 : |2 * x - 1| ≤ 1 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hq : |-(t * (2 * x - 1)) / wt a x ^ 2| ≤ t / δ ^ 2 := by
      rw [abs_div, abs_neg, abs_mul, abs_of_pos ht, abs_of_pos (pow_pos hwpos 2)]
      calc t * |2 * x - 1| / wt a x ^ 2 ≤ t * 1 / δ ^ 2 := by
            apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h2 ht.le) (by positivity)
            nlinarith
        _ = t / δ ^ 2 := by ring
    unfold FF'
    rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg hβ]
    refine mul_le_mul_of_nonneg_left ?_ hβ
    exact mul_le_mul hg (by rwa [Real.norm_eq_abs]) (norm_nonneg _) ((norm_nonneg _).trans hg)
  · exact hβi.integrableOn.mul_const _
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx a ha => ?_)
    have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
    have hwpos : 0 < wt a x := by linarith [hwlow a ha x hx']
    have hin : HasDerivAt (fun a => t / wt a x) (-(t * (2 * x - 1)) / wt a x ^ 2) a := by
      have := (hasDerivAt_const a t).div (hasDerivAt_wt a x) hwpos.ne'
      exact this.congr_deriv (by ring)
    have hG := Gc_hasDerivAt (k := 2 * r) (by linarith) (div_pos ht hwpos)
    exact (hG.comp a hin).const_mul (betaPDFReal r r x)

/-- The derivative is `-(t^(2r)/Γ(2r))` times the sign integral. -/
lemma FF'_eq (hr : 0 < r) (ht : 0 < t) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    FF' r t a x = -(t ^ (2 * r) / Real.Gamma (2 * r)) *
      (betaPDFReal r r x * E0 r t a x * ((2 * x - 1) / wt a x)) := by
  have hw : 0 < wt a x := wt_pos ha0 ha1 ⟨hx.1.le, hx.2.le⟩
  have hG := Real.Gamma_pos_of_pos (by linarith : 0 < 2 * r)
  unfold FF' E0
  rw [gammaPDFReal, if_pos (div_pos ht hw).le, Real.one_rpow, Real.div_rpow ht.le hw.le,
    Real.rpow_neg hw.le]
  have e1 : wt a x ^ (2 * r) = wt a x ^ (2 * r - 1) * wt a x := by
    rw [Real.rpow_sub_one hw.ne', div_mul_cancel₀ _ hw.ne']
  have e2 : t ^ (2 * r) = t ^ (2 * r - 1) * t := by
    rw [Real.rpow_sub_one ht.ne', div_mul_cancel₀ _ ht.ne']
  have hwr : 0 < wt a x ^ (2 * r - 1) := Real.rpow_pos_of_pos hw _
  rw [e1, e2, one_mul, neg_div]
  field_simp

lemma FF_strictMonoOn (hr : 0 < r) (ht : 0 < t) (htr : t ≤ r) :
    StrictMonoOn (FF r t) (Ico (1 / 2) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico _ _) (fun a ha => ?_) (fun a ha => ?_)
  · exact (FF_hasDerivAt hr ht (by linarith [ha.1]) ha.2).continuousAt.continuousWithinAt
  · rw [interior_Ico] at ha
    have ha0 : 0 < a := by linarith [ha.1]
    rw [(FF_hasDerivAt hr ht ha0 ha.2).deriv,
      setIntegral_congr_fun measurableSet_Ioo (fun x hx => FF'_eq hr ht ha0 ha.2 hx),
      integral_const_mul]
    have hK : 0 < t ^ (2 * r) / Real.Gamma (2 * r) :=
      div_pos (Real.rpow_pos_of_pos ht _) (Real.Gamma_pos_of_pos (by linarith))
    have hS := sign_neg hr ht htr ha.1 ha.2
    nlinarith

end deriv

section link

variable {r t : ℝ}

lemma gamma_Iic_zero {k : ℝ} : gammaMeasure k 1 (Iic 0) = 0 := by
  rw [gammaMeasure, withDensity_apply _ measurableSet_Iic, setLIntegral_congr Iio_ae_eq_Iic.symm]
  exact lintegral_gammaPDF_of_nonpos le_rfl

lemma linearGamma_eq_FF (hr : 0 < r) (ht : 0 < t) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (linearGamma r p (1 - p)).real (Iic t) = FF r t p := by
  have hγ := isProbabilityMeasure_gammaMeasure hr one_pos
  have hγ2 := isProbabilityMeasure_gammaMeasure (by linarith : 0 < 2 * r) one_pos
  have hβ := isProbabilityMeasureBeta hr hr
  set γ := gammaMeasure r 1
  -- both coordinates are positive almost surely
  have hpos : ∀ᵐ q ∂(γ.prod γ), 0 < q.1 ∧ 0 < q.2 := by
    have h1 : (γ.prod γ) (Iic 0 ×ˢ univ) = 0 := by rw [Measure.prod_prod, gamma_Iic_zero, zero_mul]
    have h2 : (γ.prod γ) (univ ×ˢ Iic 0) = 0 := by rw [Measure.prod_prod, gamma_Iic_zero, mul_zero]
    have e1 := measure_eq_zero_iff_ae_notMem.1 h1
    have e2 := measure_eq_zero_iff_ae_notMem.1 h2
    filter_upwards [e1, e2] with q hq1 hq2
    simp only [mem_prod, mem_Iic, mem_univ, and_true, true_and, not_le] at hq1 hq2
    exact ⟨hq1, hq2⟩
  set ψ : ℝ × ℝ → ℝ := fun z => z.1 * wt p z.2 with hψ
  have hψm : Measurable ψ := by simp only [hψ, wt]; fun_prop
  have hφm : Measurable fun q : ℝ × ℝ => (q.1 + q.2, q.1 / (q.1 + q.2)) := by fun_prop
  have hlaw : linearGamma r p (1 - p) = ((gammaMeasure (2 * r) 1).prod (betaMeasure r r)).map ψ := by
    rw [← A3_betaGamma r hr, Measure.map_map hψm hφm, linearGamma]
    refine Measure.map_congr ?_
    filter_upwards [hpos] with q hq
    have hS : q.1 + q.2 ≠ 0 := by linarith [hq.1, hq.2]
    simp only [hψ, Function.comp, wt]
    field_simp
    ring
  have hset : MeasurableSet (ψ ⁻¹' Iic t) := hψm measurableSet_Iic
  rw [hlaw, measureReal_def, Measure.map_apply hψm measurableSet_Iic, Measure.prod_apply_symm hset,
    betaMeasure, lintegral_withDensity_eq_lintegral_mul _ (by unfold betaPDF; fun_prop)
      (measurable_measure_prodMk_right hset)]
  have hfin : ∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ betaPDFReal r r v * Gc (2 * r) (t / wt p v) := fun v _ =>
    mul_nonneg (betaPDFReal_nonneg' r v hr) (Gc_nonneg _ _)
  unfold FF
  rw [integral_eq_lintegral_of_nonneg_ae ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ hfin))
    (((measurable_betaPDFReal r r).mul ((Monotone.measurable fun y z h => Gc_mono
      (by linarith : 0 < 2 * r) h).comp (measurable_const.div (by unfold wt; fun_prop)))).aestronglyMeasurable),
    ← lintegral_indicator measurableSet_Ioo]
  congr 1
  refine lintegral_congr fun v => ?_
  simp only [Pi.mul_apply]
  by_cases hv : v ∈ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem hv]
    have hw : 0 < wt p v := wt_pos hp0 hp1 ⟨hv.1.le, hv.2.le⟩
    have hsl : (fun x => (x, v)) ⁻¹' (ψ ⁻¹' Iic t) = Iic (t / wt p v) := by
      ext x; simp only [hψ, mem_preimage, mem_Iic, le_div_iff₀ hw]
    rw [hsl, betaPDF, ← ofReal_measureReal (μ := gammaMeasure (2 * r) 1) (s := Iic (t / wt p v)),
      ← ENNReal.ofReal_mul (betaPDFReal_nonneg' r v hr)]
    rfl
  · rw [indicator_of_notMem hv]
    have : betaPDF r r v = 0 := by
      simp only [mem_Ioo, not_and_or, not_lt] at hv
      rcases hv with h | h
      · exact betaPDF_eq_zero_of_nonpos h
      · exact betaPDF_eq_zero_of_one_le h
    rw [this, zero_mul]

end link

end A1aux

open A1aux in
theorem A1_schur (r p q u : ℝ) (hr : 0 < r) (hp : 1 / 2 ≤ p) (hpq : p < q) (hq : q < 1)
    (hu : 0 < u) (hur : u ≤ r) :
    (linearGamma r p (1 - p)).real (Iic u) < (linearGamma r q (1 - q)).real (Iic u) := by
  rw [linearGamma_eq_FF hr hu (by linarith) (by linarith),
    linearGamma_eq_FF hr hu (by linarith) hq]
  exact FF_strictMonoOn hr hu hur ⟨hp, by linarith⟩ ⟨by linarith, hq⟩ hpq


section B1

open Complex

lemma B1_cpow_mul {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) (w : ℂ) :
    (x * y) ^ w = x ^ w * y ^ w := by
  have hx0 : x ≠ 0 := fun h => by simp [h] at hx
  have hy0 : y ≠ 0 := fun h => by simp [h] at hy
  have hax : |arg x| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hx)
  have hay : |arg y| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hy)
  have hlog : log (x * y) = log x + log y := by
    refine log_mul hx0 hy0 ⟨?_, ?_⟩
    · have := (abs_lt.1 hax).1; have := (abs_lt.1 hay).1; linarith
    · have := (abs_lt.1 hax).2; have := (abs_lt.1 hay).2; linarith [Real.pi_pos]
  rw [cpow_def_of_ne_zero (mul_ne_zero hx0 hy0), cpow_def_of_ne_zero hx0, cpow_def_of_ne_zero hy0,
    hlog, add_mul, Complex.exp_add]

lemma B1_pdf_mul_exp {k : ℝ} {t : ℝ} (ht : t < 1) (x : ℝ) :
    gammaPDFReal k 1 x * Real.exp (t * x) = (1 - t) ^ (-k) * gammaPDFReal k (1 - t) x := by
  have h1t : 0 < 1 - t := by linarith
  unfold gammaPDFReal
  split_ifs with hx
  · have h1 : (1 - t) ^ (-k) * (1 - t) ^ k = 1 := by
      rw [← Real.rpow_add h1t]; simp
    have h2 : Real.exp (-(1 * x)) * Real.exp (t * x) = Real.exp (-((1 - t) * x)) := by
      rw [← Real.exp_add]; ring_nf
    rw [Real.one_rpow]
    calc 1 / Real.Gamma k * x ^ (k - 1) * Real.exp (-(1 * x)) * Real.exp (t * x)
        = 1 / Real.Gamma k * x ^ (k - 1) * (Real.exp (-(1 * x)) * Real.exp (t * x)) := by ring
      _ = ((1 - t) ^ (-k) * (1 - t) ^ k) / Real.Gamma k * x ^ (k - 1) *
            Real.exp (-((1 - t) * x)) := by rw [h1, h2]
      _ = _ := by ring
  · simp

lemma B1_integrable_pdf {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    Integrable (gammaPDFReal k r) := by
  have h : gammaPDFReal k r = fun x => (gammaPDF k r x).toReal := by
    funext x
    rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg hk hr x)]
  rw [h]
  exact integrable_toReal_of_lintegral_ne_top (measurable_gammaPDFReal k r).ennreal_ofReal.aemeasurable
    (by rw [lintegral_gammaPDF_eq_one hk hr]; exact ENNReal.one_ne_top)

lemma B1_integral_pdf {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    ∫ x, gammaPDFReal k r x = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (gammaPDFReal_nonneg hk hr))
    (measurable_gammaPDFReal k r).aestronglyMeasurable]
  have : (fun x => ENNReal.ofReal (gammaPDFReal k r x)) = gammaPDF k r := rfl
  rw [this, lintegral_gammaPDF_eq_one hk hr]; simp

lemma B1_integral_gamma {k : ℝ} (hk : 0 < k) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) :
    ∫ x, g x ∂(gammaMeasure k 1) = ∫ x, gammaPDFReal k 1 x • g x := by
  rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul (show Measurable (gammaPDF k 1) from (measurable_gammaPDFReal k 1).ennreal_ofReal)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  funext x
  rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg hk one_pos x)]

lemma B1_integrable_gamma_iff {k : ℝ} (hk : 0 < k) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℝ → E) :
    Integrable g (gammaMeasure k 1) ↔ Integrable (fun x => gammaPDFReal k 1 x • g x) := by
  rw [gammaMeasure, integrable_withDensity_iff_integrable_smul' (show Measurable (gammaPDF k 1) from (measurable_gammaPDFReal k 1).ennreal_ofReal)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have : (fun x => (gammaPDF k 1 x).toReal • g x) = fun x => gammaPDFReal k 1 x • g x := by
    funext x; rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg hk one_pos x)]
  rw [this]

lemma B1_ae_nonneg {k : ℝ} : ∀ᵐ x ∂(gammaMeasure k 1), 0 ≤ x := by
  rw [ae_iff]
  have : {a : ℝ | ¬ 0 ≤ a} = Iio 0 := by ext; simp
  rw [this, gammaMeasure, withDensity_apply _ measurableSet_Iio, lintegral_gammaPDF_of_nonpos le_rfl]

lemma B1_integrableExp {k : ℝ} (hk : 0 < k) {t : ℝ} (ht : t < 1) :
    Integrable (fun x => Real.exp (t * x)) (gammaMeasure k 1) := by
  rw [B1_integrable_gamma_iff hk]
  have : (fun x => gammaPDFReal k 1 x • Real.exp (t * x)) =
      fun x => (1 - t) ^ (-k) * gammaPDFReal k (1 - t) x := by
    funext x; rw [smul_eq_mul, B1_pdf_mul_exp ht]
  rw [this]
  exact (B1_integrable_pdf hk (by linarith)).const_mul _

lemma B1_mgf {k : ℝ} (hk : 0 < k) {t : ℝ} (ht : t < 1) :
    mgf id (gammaMeasure k 1) t = (1 - t) ^ (-k) := by
  rw [mgf, B1_integral_gamma hk]
  simp only [id_eq, smul_eq_mul]
  simp_rw [B1_pdf_mul_exp ht]
  rw [integral_const_mul, B1_integral_pdf hk (by linarith), mul_one]

lemma B1_complexMGF {k : ℝ} (hk : 0 < k) {z : ℂ} (hz : z.re < 1) :
    complexMGF id (gammaMeasure k 1) z = (1 - z) ^ (-(k : ℂ)) := by
  set U : Set ℂ := {z | z.re < 1} with hU
  have hUo : IsOpen U := isOpen_lt Complex.continuous_re continuous_const
  have hsub : Iio (1 : ℝ) ⊆ interior (integrableExpSet id (gammaMeasure k 1)) :=
    interior_maximal (fun t ht => B1_integrableExp hk ht) isOpen_Iio
  have hX : AnalyticOnNhd ℂ (complexMGF id (gammaMeasure k 1)) U :=
    analyticOnNhd_complexMGF.mono fun z hz => hsub hz
  have hf : AnalyticOnNhd ℂ (fun z : ℂ => (1 - z) ^ (-(k : ℂ))) U := by
    refine DifferentiableOn.analyticOnNhd ?_ hUo
    refine DifferentiableOn.cpow_const (by fun_prop) fun z hz => ?_
    rw [Complex.mem_slitPlane_iff]
    left
    simp only [Complex.sub_re, Complex.one_re]
    have : z.re < 1 := hz
    linarith
  have hconv : Convex ℝ U := convex_halfSpace_re_lt 1
  have heq := hX.eqOn_of_preconnected_of_frequently_eq hf hconv.isPreconnected
    (z₀ := (0 : ℂ)) (by simp [hU]) ?_
  · exact heq hz
  have h_real : ∃ᶠ (x : ℝ) in 𝓝[≠] 0,
      complexMGF id (gammaMeasure k 1) x = (1 - (x : ℂ)) ^ (-(k : ℂ)) := by
    have hev : ∀ᶠ (x : ℝ) in 𝓝[≠] 0, x < 1 :=
      nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
    refine (hev.mono fun x hx => ?_).frequently
    rw [complexMGF_ofReal, B1_mgf hk hx]
    rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_cpow (by linarith : (0 : ℝ) ≤ 1 - x)]
    push_cast; rfl
  rw [frequently_iff_seq_forall] at h_real ⊢
  obtain ⟨xs, hx_tendsto, hx_eq⟩ := h_real
  refine ⟨fun n ↦ xs n, ?_, fun n ↦ ?_⟩
  · rw [tendsto_nhdsWithin_iff] at hx_tendsto ⊢
    constructor
    · rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, tendsto_ofReal_iff]
      exact hx_tendsto.1
    · simpa using hx_tendsto.2
  · simp [hx_eq]

lemma B1_charFun_gamma {k : ℝ} (hk : 0 < k) (s : ℝ) :
    charFun (gammaMeasure k 1) s = (1 - s * I) ^ (-(k : ℂ)) := by
  rw [← complexMGF_id_mul_I, B1_complexMGF hk (by simp)]

lemma B1_charFun_linear {k : ℝ} (hk : 0 < k) (c₁ c₂ t : ℝ) :
    charFun (linearGamma k c₁ c₂) t =
      (1 - ((c₁ * t : ℝ) : ℂ) * I) ^ (-(k : ℂ)) * (1 - ((c₂ * t : ℝ) : ℂ) * I) ^ (-(k : ℂ)) := by
  have := isProbabilityMeasure_gammaMeasure hk one_pos
  rw [linearGamma, charFun_apply_real, integral_map (by fun_prop)
    (Continuous.aestronglyMeasurable (by fun_prop))]
  have : (fun p : ℝ × ℝ => cexp (↑t * ↑(c₁ * p.1 + c₂ * p.2) * I)) =
      fun p => cexp (↑(c₁ * t) * ↑p.1 * I) * cexp (↑(c₂ * t) * ↑p.2 * I) := by
    funext p; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [this, integral_prod_mul (fun x : ℝ => cexp (↑(c₁ * t) * ↑x * I))
    (fun y : ℝ => cexp (↑(c₂ * t) * ↑y * I))]
  rw [← charFun_apply_real, ← charFun_apply_real, B1_charFun_gamma hk, B1_charFun_gamma hk]

lemma B1_charFun_mix {k : ℝ} (hk : 0 < k) (τ t : ℝ) (hτ : 0 ≤ τ) :
    charFun (((gammaMeasure k 1).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ => 2 * p.1 + Real.sqrt (2 * τ * p.1) * p.2)) t =
      (1 - (2 * t * I - τ * t ^ 2)) ^ (-(k : ℂ)) := by
  have := isProbabilityMeasure_gammaMeasure hk one_pos
  rw [charFun_apply_real, integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop))]
  have hint : Integrable (fun p : ℝ × ℝ => cexp (↑t * ↑(2 * p.1 + √(2 * τ * p.1) * p.2) * I))
      ((gammaMeasure k 1).prod (gaussianReal 0 1)) := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun p => ?_)
    rw [show (↑t * ↑(2 * p.1 + √(2 * τ * p.1) * p.2) * I : ℂ) =
      ((t * (2 * p.1 + √(2 * τ * p.1) * p.2) : ℝ) : ℂ) * I by push_cast; ring]
    rw [Complex.norm_exp_ofReal_mul_I]
  rw [integral_prod _ hint]
  have hin : ∀ x : ℝ, 0 ≤ x →
      ∫ y, cexp (↑t * ↑(2 * x + √(2 * τ * x) * y) * I) ∂gaussianReal 0 1 =
        cexp ((2 * t * I - τ * t ^ 2) * x) := by
    intro x hx
    have h1 : (fun y : ℝ => cexp (↑t * ↑(2 * x + √(2 * τ * x) * y) * I)) =
        fun y : ℝ => cexp (↑(2 * t * x) * I) * cexp (↑(t * √(2 * τ * x)) * ↑y * I) := by
      funext y; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [h1, integral_const_mul, ← charFun_apply_real, charFun_gaussianReal, ← Complex.exp_add]
    congr 1
    have hs : (√(2 * τ * x)) ^ 2 = 2 * τ * x := Real.sq_sqrt (by positivity)
    have hs' : ((√(2 * τ * x) : ℝ) : ℂ) ^ 2 = 2 * τ * x := by
      rw [← Complex.ofReal_pow, hs]; push_cast; ring
    push_cast
    linear_combination (-(t : ℂ) ^ 2 / 2) * hs'
  rw [integral_congr_ae (B1_ae_nonneg.mono fun x hx => hin x hx)]
  have hre : (2 * (t : ℂ) * I - τ * t ^ 2).re < 1 := by
    have : (2 * (t : ℂ) * I - τ * t ^ 2).re = -(τ * t ^ 2) := by
      simp [Complex.mul_re, pow_two]
    rw [this]; nlinarith [sq_nonneg t]
  rw [← B1_complexMGF hk hre]
  simp [complexMGF]

theorem B1_mixture (r a : ℝ) (hr : 0 < r) (ha : 1 < a) :
    linearGamma r (1 + a) (1 - a) =
      ((gammaMeasure r 1).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ => 2 * p.1 + Real.sqrt (2 * (a ^ 2 - 1) * p.1) * p.2) := by
  have := isProbabilityMeasure_gammaMeasure hr one_pos
  have : IsProbabilityMeasure (linearGamma r (1 + a) (1 - a)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  have : IsProbabilityMeasure (((gammaMeasure r 1).prod (gaussianReal 0 1)).map
      (fun p : ℝ × ℝ => 2 * p.1 + Real.sqrt (2 * (a ^ 2 - 1) * p.1) * p.2)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  apply Measure.ext_of_charFun
  funext t
  rw [B1_charFun_linear hr, B1_charFun_mix hr _ t (by nlinarith),
    ← B1_cpow_mul (by simp) (by simp)]
  congr 1
  push_cast
  linear_combination ((1 - (a : ℂ) ^ 2) * (t : ℂ) ^ 2) * I_sq

end B1



/-! # Piece B of arxiv-2002.01884-c2 (Gaunt-Ouimet Theorem 2.2, Gaunt-Merkle Conjecture 3.3)

`B_conj33` with the statement of Interfaces.lean word for word; helpers in `namespace Bpiece`.
Uses `median` and the median lemmas of Interfaces, and ingredient B1 (`B1_mixture` and the
`B1_` helpers of B1.lean). Route (paper proof checked; same as the Mac mini note):
* B1 turns `linearGamma r a (2 - a)` into the mixture `2G + √(2τG) N`, τ = (a-1)² - 1.
* cdf: F(t) = 1/2 + ∫ f(x) g((t - 2x)/√(2τx)) dx, f the Γ(r,1) density, g = Φ - 1/2.
* x = q eʸ and pairing y with -y: F(2q) - 1/2 = (q^r/Γ(r)) ∫_{y>0} D(y) g(c sinh(y/2)) dy,
  D(y) = E(-y) - E(y), E(y) = exp(r y - q eʸ), c = 4q/√(2τq).
* D > 0 iff r y < q sinh y; sinh convex, so once positive D stays positive.
* g(λu)/g(u) increases for 0 < λ < 1, since g(x) = x φ(x) K(x) with K(x) = ∫₀¹ e^{x²(1-s²)/2} ds
  increasing (the paper's ρ = xφ/g decreasing).
* At t = the median for τ₁ the integral is ≥ 0; for τ₂ > τ₁ (smaller c) it is > 0 by the
  ratio argument with no derivative in the parameter, so the median for τ₂ is smaller
  (`median_lt_of_half_lt`, no atoms). The median is positive since F(0) < 1/2. -/

namespace Bpiece

/-- The standard normal density. -/
noncomputable def B_phi (u : ℝ) : ℝ := gaussianPDFReal 0 1 u

/-- `Φ(u) - 1/2` for the standard normal cdf `Φ`. -/
noncomputable def B_g (u : ℝ) : ℝ := ∫ v in (0 : ℝ)..u, B_phi v

/-- `∫₀¹ exp(x²(1 - s²)/2) ds`, so that `B_g x = x · φ(x) · B_K x`. -/
noncomputable def B_K (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, Real.exp (x ^ 2 * (1 - s ^ 2) / 2)

lemma B_phi_eq (u : ℝ) : B_phi u = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2)) := by
  simp only [B_phi, gaussianPDFReal]; push_cast; simp only [sub_zero, mul_one]; congr 2; ring

lemma B_phi_cont : Continuous B_phi := by
  have : B_phi = fun u => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2)) := funext B_phi_eq
  rw [this]; fun_prop

lemma B_phi_pos (u : ℝ) : 0 < B_phi u := gaussianPDFReal_pos _ _ _ one_ne_zero

lemma B_phi_neg (u : ℝ) : B_phi (-u) = B_phi u := by simp [B_phi_eq]

lemma B_g_hasDerivAt (u : ℝ) : HasDerivAt B_g (B_phi u) u :=
  (B_phi_cont.integral_hasStrictDerivAt 0 u).hasDerivAt

lemma B_g_cont : Continuous B_g := continuous_iff_continuousAt.2 fun u => (B_g_hasDerivAt u).continuousAt

lemma B_g_zero : B_g 0 = 0 := by simp [B_g]

lemma B_g_neg (u : ℝ) : B_g (-u) = -B_g u := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := u) B_phi
  simp only [B_phi_neg, neg_zero] at h
  rw [B_g, B_g, h, intervalIntegral.integral_symm]

lemma B_g_pos {u : ℝ} (hu : 0 < u) : 0 < B_g u :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (B_phi_cont.intervalIntegrable _ _)
    (fun x _ => B_phi_pos x) hu

lemma B_g_neg_of_neg {u : ℝ} (hu : u < 0) : B_g u < 0 := by
  have := B_g_pos (neg_pos.2 hu); rw [B_g_neg] at this; linarith

lemma B_cdf (u : ℝ) : (gaussianReal 0 1).real (Iic u) = 1 / 2 + B_g u := by
  have hint : Integrable B_phi := integrable_gaussianPDFReal 0 1
  have h1 : (gaussianReal 0 1).real (Iic u) = ∫ x in Iic u, B_phi x := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun x _ =>
        (gaussianPDFReal_pos 0 1 x one_ne_zero).le)]
    rfl
  have h2 : ∫ x in Iic (0 : ℝ), B_phi x = 1 / 2 := by
    have hs := intervalIntegral.integral_Iic_add_Ioi (b := 0) hint.integrableOn hint.integrableOn
    have hn : ∫ x in Ioi (0 : ℝ), B_phi x = ∫ x in Iic (0 : ℝ), B_phi x := by
      have := integral_comp_neg_Ioi 0 B_phi
      simp only [B_phi_neg, neg_zero] at this
      exact this
    have h1' : ∫ x, B_phi x = 1 := integral_gaussianPDFReal_eq_one 0 one_ne_zero
    linarith
  have h3 := intervalIntegral.integral_Iic_sub_Iic (a := 0) (b := u) hint.integrableOn hint.integrableOn
  rw [h1, B_g]; linarith

lemma B_g_abs_le (u : ℝ) : |B_g u| ≤ 1 / 2 := by
  have h := B_cdf u
  have h0 : 0 ≤ (gaussianReal 0 1).real (Iic u) := measureReal_nonneg
  have h1 : (gaussianReal 0 1).real (Iic u) ≤ 1 := measureReal_le_one
  rw [abs_le]; constructor <;> linarith

lemma B_g_eq (x : ℝ) : B_g x = x * B_phi x * B_K x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [B_g_zero]
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) B_phi hx
  simp only [mul_zero, mul_one, smul_eq_mul] at h
  have h2 : (∫ s in (0 : ℝ)..1, B_phi (x * s)) = B_phi x * B_K x := by
    rw [B_K, ← intervalIntegral.integral_const_mul]
    congr 1; funext s
    rw [B_phi_eq, B_phi_eq, mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [B_g, ← mul_inv_cancel_left₀ hx (∫ v in (0 : ℝ)..x, B_phi v), ← h, h2]; ring

lemma B_K_strictMonoOn : StrictMonoOn B_K (Ici 0) := by
  intro x hx y hy hxy
  simp only [mem_Ici] at hx hy
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (by fun_prop) (by fun_prop)
  · intro s hs
    apply Real.exp_le_exp.2
    have : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have : x ^ 2 ≤ y ^ 2 := by nlinarith
    nlinarith
  · refine ⟨0, by simp, ?_⟩
    apply Real.exp_lt_exp.2
    nlinarith

lemma B_ratio_strictMonoOn {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    StrictMonoOn (fun u => B_g (l * u) / B_g u) (Ioi 0) := by
  have hd : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt (fun u => B_g (l * u) / B_g u)
      ((B_phi (l * u) * l * B_g u - B_g (l * u) * B_phi u) / B_g u ^ 2) u := by
    intro u hu
    have h1 : HasDerivAt (fun u => B_g (l * u)) (B_phi (l * u) * l) u := by
      have := (B_g_hasDerivAt (l * u)).comp u ((hasDerivAt_id u).const_mul l)
      simpa [Function.comp_def] using this
    exact h1.div (B_g_hasDerivAt u) (B_g_pos hu).ne'
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro u hu; exact (hd u hu).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ioi] at hu
    rw [(hd u hu).deriv]
    have hu' : (0 : ℝ) < u := hu
    apply div_pos _ (pow_pos (B_g_pos hu') 2)
    rw [B_g_eq u, B_g_eq (l * u)]
    have hK : B_K (l * u) < B_K u :=
      B_K_strictMonoOn (by simp only [mem_Ici]; positivity) (le_of_lt hu')
        (by nlinarith)
    have := B_phi_pos u; have := B_phi_pos (l * u)
    have : 0 < l * u * B_phi (l * u) * B_phi u := by positivity
    nlinarith

/-! ### The pairing integral and the comparison of two parameters -/

/-- `exp(r y - q eʸ)`: the gamma density after `x = q eʸ`, up to `q^r / Γ(r)`. -/
noncomputable def B_E (r q y : ℝ) : ℝ := Real.exp (r * y - q * Real.exp y)

/-- The paired density `D(y) = E(-y) - E(y)`. -/
noncomputable def B_D (r q y : ℝ) : ℝ := B_E r q (-y) - B_E r q y

/-- `∫_{y > 0} D(y) · g(c sinh(y/2)) dy`. -/
noncomputable def B_P (r q c : ℝ) : ℝ := ∫ y in Ioi 0, B_D r q y * B_g (c * Real.sinh (y / 2))

lemma B_E_cont (r q : ℝ) : Continuous (B_E r q) := by unfold B_E; fun_prop

lemma B_D_cont (r q : ℝ) : Continuous (B_D r q) := by unfold B_D B_E; fun_prop

lemma B_D_pos_iff (r q y : ℝ) : 0 < B_D r q y ↔ r * y < q * Real.sinh y := by
  rw [B_D, B_E, B_E, sub_pos, Real.exp_lt_exp, Real.sinh_eq]
  constructor <;> intro h <;> linarith

lemma B_sinh_mul_le {y₁ y₂ : ℝ} (h₁ : 0 < y₁) (h₁₂ : y₁ < y₂) :
    Real.sinh y₁ * y₂ ≤ Real.sinh y₂ * y₁ := by
  have hconv : ConvexOn ℝ (Ici 0) Real.sinh := by
    apply MonotoneOn.convexOn_of_deriv (convex_Ici 0) Real.continuous_sinh.continuousOn
      Real.differentiable_sinh.differentiableOn
    rw [interior_Ici, Real.deriv_sinh]
    intro a ha b hb hab
    simp only [mem_Ioi] at ha hb
    exact Real.cosh_le_cosh.2 (by rw [abs_of_pos ha, abs_of_pos hb]; exact hab)
  have hy₂ : 0 < y₂ := by linarith
  have h : Real.sinh ((1 - y₁ / y₂) • (0 : ℝ) + (y₁ / y₂) • y₂) ≤
      (1 - y₁ / y₂) • Real.sinh 0 + (y₁ / y₂) • Real.sinh y₂ :=
    hconv.2 (by simp) (by simp only [mem_Ici]; linarith)
      (by rw [sub_nonneg, div_le_one hy₂]; linarith) (by positivity) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.sinh_zero] at h
  rw [div_mul_cancel₀ _ hy₂.ne'] at h
  have := mul_le_mul_of_nonneg_right h hy₂.le
  rw [mul_comm (y₁ / y₂), mul_assoc, div_mul_cancel₀ _ hy₂.ne'] at this
  linarith

lemma B_D_stays_pos {r q y₁ y₂ : ℝ} (hq : 0 < q) (h₁ : 0 < y₁) (h₁₂ : y₁ < y₂)
    (h : 0 < B_D r q y₁) : 0 < B_D r q y₂ := by
  rw [B_D_pos_iff] at h ⊢
  have hs := B_sinh_mul_le h₁ h₁₂
  have hy₂ : 0 < y₂ := by linarith
  have e1 := mul_lt_mul_of_pos_right h hy₂
  have e2 := mul_le_mul_of_nonneg_left hs hq.le
  have : y₁ * (r * y₂) < y₁ * (q * Real.sinh y₂) := by nlinarith
  exact lt_of_mul_lt_mul_left this h₁.le

lemma B_D_eventually_pos {r q : ℝ} (hr : 0 < r) (hq : 0 < q) : ∃ y, 0 < y ∧ 0 < B_D r q y := by
  refine ⟨4 * r / q + 1, by positivity, ?_⟩
  rw [B_D_pos_iff, Real.sinh_eq]
  set y := 4 * r / q + 1 with hy
  have hy0 : 0 < y := by positivity
  have hqy : q * y = 4 * r + q := by rw [hy]; field_simp
  have e1 := Real.quadratic_le_exp_of_nonneg hy0.le
  have e2 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have : r * y < q * y ^ 2 / 4 := by nlinarith
  nlinarith

lemma B_Dg_integrableOn {r q : ℝ} (hE : Integrable (B_E r q)) (c : ℝ) :
    IntegrableOn (fun y => B_D r q y * B_g (c * Real.sinh (y / 2))) (Ioi 0) := by
  refine Integrable.mono' (g := fun y => B_E r q (-y) + B_E r q y)
    (hE.comp_neg.add hE).integrableOn ?_ (ae_of_all _ fun y => ?_)
  · exact ((B_D_cont r q).mul (B_g_cont.comp (by fun_prop))).aestronglyMeasurable
  · have h1 := B_g_abs_le (c * Real.sinh (y / 2))
    have h2 : |B_D r q y| ≤ B_E r q (-y) + B_E r q y := by
      have := Real.exp_pos (r * (-y) - q * Real.exp (-y))
      have := Real.exp_pos (r * y - q * Real.exp y)
      rw [abs_le]; unfold B_D B_E; constructor <;> linarith
    rw [Real.norm_eq_abs, abs_mul]
    have := abs_nonneg (B_D r q y)
    have := abs_nonneg (B_g (c * Real.sinh (y / 2)))
    nlinarith

/-- The comparison step: if the pairing integral is `≥ 0` at `c₁`, it is `> 0` at any smaller
`c₂ > 0`. (D changes sign at most once, from minus to plus, and the ratio
`g(c₂ s)/g(c₁ s)` increases in `s`.) -/
lemma B_P_pos {r q c₁ c₂ : ℝ} (hr : 0 < r) (hq : 0 < q) (hc₂ : 0 < c₂) (hc : c₂ < c₁)
    (hE : Integrable (B_E r q)) (h₁ : 0 ≤ B_P r q c₁) : 0 < B_P r q c₂ := by
  have hc₁ : 0 < c₁ := by linarith
  set R : ℝ → ℝ := fun y => B_g (c₂ * Real.sinh (y / 2)) / B_g (c₁ * Real.sinh (y / 2)) with hRdef
  have hs : ∀ y : ℝ, 0 < y → 0 < Real.sinh (y / 2) := fun y hy => Real.sinh_pos_iff.2 (by linarith)
  have hg1 : ∀ y : ℝ, 0 < y → 0 < B_g (c₁ * Real.sinh (y / 2)) :=
    fun y hy => B_g_pos (mul_pos hc₁ (hs y hy))
  have hg2 : ∀ y : ℝ, 0 < y → 0 < B_g (c₂ * Real.sinh (y / 2)) :=
    fun y hy => B_g_pos (mul_pos hc₂ (hs y hy))
  have hRpos : ∀ y : ℝ, 0 < y → 0 < R y := fun y hy => div_pos (hg2 y hy) (hg1 y hy)
  have hRmono : StrictMonoOn R (Ioi 0) := by
    intro y hy z hz hyz
    simp only [mem_Ioi] at hy hz
    have hl0 : 0 < c₂ / c₁ := div_pos hc₂ hc₁
    have hl1 : c₂ / c₁ < 1 := (div_lt_one hc₁).2 hc
    have key := B_ratio_strictMonoOn hl0 hl1 (mem_Ioi.2 (mul_pos hc₁ (hs y hy)))
      (mem_Ioi.2 (mul_pos hc₁ (hs z hz)))
      (mul_lt_mul_of_pos_left (Real.sinh_lt_sinh.2 (by linarith)) hc₁)
    have e : ∀ s : ℝ, c₂ / c₁ * (c₁ * s) = c₂ * s := fun s => by field_simp
    simp only [e] at key
    exact key
  obtain ⟨y₂, hy₂, hD₂⟩ := B_D_eventually_pos hr hq
  set N : Set ℝ := {y | 0 < y ∧ B_D r q y < 0} with hN
  have hNlt : ∀ y ∈ N, ∀ z : ℝ, 0 < z → 0 < B_D r q z → y < z := by
    rintro y ⟨hy, hDy⟩ z hz hDz
    by_contra h
    push Not at h
    rcases h.lt_or_eq with h | h
    · have := B_D_stays_pos hq hz h hDz; linarith
    · subst h; linarith
  have hbdd : BddAbove (R '' N) := ⟨R y₂, by
    rintro _ ⟨y, hy, rfl⟩
    exact (hRmono (mem_Ioi.2 hy.1) (mem_Ioi.2 hy₂) (hNlt y hy y₂ hy₂ hD₂)).le⟩
  set cst := sSup (R '' N) with hcst
  have hcst_le : ∀ z : ℝ, 0 < z → 0 < B_D r q z → cst ≤ R z := by
    intro z hz hDz
    rcases (R '' N).eq_empty_or_nonempty with h | h
    · rw [hcst, h, Real.sSup_empty]; exact (hRpos z hz).le
    · apply csSup_le h
      rintro _ ⟨y, hy, rfl⟩
      exact (hRmono (mem_Ioi.2 hy.1) (mem_Ioi.2 hz) (hNlt y hy z hz hDz)).le
  have hcst0 : 0 ≤ cst := by
    rcases (R '' N).eq_empty_or_nonempty with h | h
    · rw [hcst, h, Real.sSup_empty]
    · obtain ⟨_, ⟨y, hy, rfl⟩⟩ := h
      exact (hRpos y hy.1).le.trans (le_csSup hbdd ⟨y, hy, rfl⟩)
  set H : ℝ → ℝ := fun y => B_D r q y * B_g (c₂ * Real.sinh (y / 2)) -
    cst * (B_D r q y * B_g (c₁ * Real.sinh (y / 2))) with hHdef
  have hH : ∀ y : ℝ, 0 < y → H y = B_D r q y * B_g (c₁ * Real.sinh (y / 2)) * (R y - cst) := by
    intro y hy
    have := (hg1 y hy).ne'
    simp only [hHdef, hRdef]
    rw [mul_sub, mul_assoc (B_D r q y), mul_div_cancel₀ _ this]
    ring
  have hHnn : ∀ y : ℝ, 0 < y → 0 ≤ H y := by
    intro y hy
    rw [hH y hy]
    rcases lt_trichotomy (B_D r q y) 0 with h | h | h
    · have : R y ≤ cst := le_csSup hbdd ⟨y, ⟨hy, h⟩, rfl⟩
      have h3 : B_D r q y * B_g (c₁ * Real.sinh (y / 2)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h.le (hg1 y hy).le
      nlinarith
    · simp [h]
    · exact mul_nonneg (mul_nonneg h.le (hg1 y hy).le) (by linarith [hcst_le y hy h])
  have hHpos : ∀ y : ℝ, y₂ < y → 0 < H y := by
    intro y hy
    have hy0 : 0 < y := by linarith
    have hD := B_D_stays_pos hq hy₂ hy hD₂
    rw [hH y hy0]
    exact mul_pos (mul_pos hD (hg1 y hy0))
      (by linarith [hRmono (mem_Ioi.2 hy₂) (mem_Ioi.2 hy0) hy, hcst_le y₂ hy₂ hD₂])
  have hI1 := B_Dg_integrableOn hE c₁
  have hI2 := B_Dg_integrableOn hE c₂
  have hHint : IntegrableOn H (Ioi 0) := hI2.sub (hI1.const_mul cst)
  have hHposint : 0 < ∫ y in Ioi 0, H y := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae _ hHint]
    · calc (0 : ENNReal) < volume (Ioi y₂) := by simp
        _ ≤ volume (Function.support H ∩ Ioi 0) :=
          measure_mono fun y hy => ⟨(hHpos y hy).ne', lt_trans hy₂ hy⟩
    · exact (ae_restrict_mem measurableSet_Ioi).mono fun y hy => hHnn y hy
  have hsplit : ∫ y in Ioi 0, H y = B_P r q c₂ - cst * B_P r q c₁ := by
    simp only [hHdef, B_P]
    rw [integral_sub hI2 (hI1.const_mul cst), integral_const_mul]
  nlinarith [mul_nonneg hcst0 h₁]


/-! ### The mixture side: cdf as a gamma integral, the substitution `x = q eʸ`, the pairing -/

/-- The Gaussian mixture `2G + √(2τG) N` of B1. -/
noncomputable def B_mix (r τ : ℝ) : Measure ℝ :=
  ((gammaMeasure r 1).prod (gaussianReal 0 1)).map
    (fun p : ℝ × ℝ => 2 * p.1 + Real.sqrt (2 * τ * p.1) * p.2)

lemma B_mix_meas (τ : ℝ) :
    Measurable (fun p : ℝ × ℝ => 2 * p.1 + Real.sqrt (2 * τ * p.1) * p.2) := by fun_prop

lemma B_ae_pos {r : ℝ} : ∀ᵐ x ∂(gammaMeasure r 1), 0 < x := by
  rw [ae_iff]
  have : {a : ℝ | ¬ 0 < a} = Iic 0 := by ext; simp
  rw [this, gammaMeasure, withDensity_apply _ measurableSet_Iic, ← setLIntegral_congr Iio_ae_eq_Iic]
  exact lintegral_gammaPDF_of_nonpos le_rfl

lemma B_mix_apply {r τ : ℝ} {A : Set ℝ} (hA : MeasurableSet A) :
    B_mix r τ A = ∫⁻ x, gaussianReal 0 1 {y | 2 * x + Real.sqrt (2 * τ * x) * y ∈ A}
      ∂(gammaMeasure r 1) := by
  rw [B_mix, Measure.map_apply (B_mix_meas τ) hA, Measure.prod_apply (B_mix_meas τ hA)]
  rfl

lemma B_mix_atom {r τ : ℝ} (hτ : 0 < τ) (t : ℝ) : B_mix r τ {t} = 0 := by
  rw [B_mix_apply (measurableSet_singleton t)]
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [lintegral_congr_ae (g := fun _ => 0)]
  · simp
  filter_upwards [B_ae_pos] with x hx
  have hs : 0 < Real.sqrt (2 * τ * x) := Real.sqrt_pos.2 (by positivity)
  have : {y | 2 * x + Real.sqrt (2 * τ * x) * y ∈ ({t} : Set ℝ)} =
      {(t - 2 * x) / Real.sqrt (2 * τ * x)} := by
    ext y
    simp only [mem_ofPred_eq, mem_singleton_iff, eq_div_iff hs.ne']
    constructor <;> intro h <;> linarith
  rw [this, measure_singleton]

lemma B_fg_zero {r τ t x : ℝ} (hx : x ≤ 0) :
    gammaPDFReal r 1 x * B_g ((t - 2 * x) / Real.sqrt (2 * τ * x)) = 0 := by
  rcases hx.lt_or_eq with hx | rfl
  · simp [gammaPDFReal, not_le.2 hx]
  · simp [B_g_zero]

lemma B_int_fg {r : ℝ} (hr : 0 < r) (w : ℝ → ℝ) (hw : Measurable w) :
    Integrable (fun x => gammaPDFReal r 1 x * B_g (w x)) := by
  refine (B1_integrable_pdf hr one_pos).mono'
    ((measurable_gammaPDFReal r 1).mul (B_g_cont.measurable.comp hw)).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  have h0 := gammaPDFReal_nonneg hr one_pos x
  have h1 := B_g_abs_le (w x)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
  nlinarith [abs_nonneg (B_g (w x))]

lemma B_mix_cdf {r τ : ℝ} (hr : 0 < r) (hτ : 0 < τ) (t : ℝ) :
    (B_mix r τ).real (Iic t) =
      1 / 2 + ∫ x, gammaPDFReal r 1 x * B_g ((t - 2 * x) / Real.sqrt (2 * τ * x)) := by
  have hγ := isProbabilityMeasure_gammaMeasure hr one_pos
  have hw : Measurable fun x : ℝ => (t - 2 * x) / Real.sqrt (2 * τ * x) := by fun_prop
  have h1 : B_mix r τ (Iic t) = ∫⁻ x, ENNReal.ofReal
      (1 / 2 + B_g ((t - 2 * x) / Real.sqrt (2 * τ * x))) ∂(gammaMeasure r 1) := by
    rw [B_mix_apply measurableSet_Iic]
    apply lintegral_congr_ae
    filter_upwards [B_ae_pos] with x hx
    have hs : 0 < Real.sqrt (2 * τ * x) := Real.sqrt_pos.2 (by positivity)
    have : {y | 2 * x + Real.sqrt (2 * τ * x) * y ∈ Iic t} =
        Iic ((t - 2 * x) / Real.sqrt (2 * τ * x)) := by
      ext y
      simp only [mem_ofPred_eq, mem_Iic, le_div_iff₀ hs]
      constructor <;> intro h <;> linarith
    rw [this, ← B_cdf, ofReal_measureReal]
  have hnn : ∀ x : ℝ, 0 ≤ 1 / 2 + B_g ((t - 2 * x) / Real.sqrt (2 * τ * x)) := fun x => by
    have := B_g_abs_le ((t - 2 * x) / Real.sqrt (2 * τ * x)); rw [abs_le] at this; linarith
  have h2 := integral_eq_lintegral_of_nonneg_ae (μ := gammaMeasure r 1) (ae_of_all _ hnn)
    ((B_g_cont.measurable.comp hw).const_add (1 / 2)).aestronglyMeasurable
  rw [measureReal_def, h1, ← h2, B1_integral_gamma hr]
  simp only [smul_eq_mul, mul_add]
  rw [integral_add ((B1_integrable_pdf hr one_pos).mul_const _) (B_int_fg hr _ hw),
    integral_mul_const, B1_integral_pdf hr one_pos, one_mul]

lemma B_image_exp {q : ℝ} (hq : 0 < q) : (fun y => q * Real.exp y) '' univ = Ioi 0 := by
  ext x
  simp only [image_univ, mem_range, mem_Ioi]
  constructor
  · rintro ⟨y, rfl⟩; positivity
  · intro hx
    refine ⟨Real.log (x / q), ?_⟩
    rw [Real.exp_log (div_pos hx hq)]; field_simp

lemma B_pdf_sub {r q : ℝ} (hq : 0 < q) (y : ℝ) :
    |q * Real.exp y| • gammaPDFReal r 1 (q * Real.exp y) = q ^ r / Real.Gamma r * B_E r q y := by
  have he := Real.exp_pos y
  rw [abs_of_pos (by positivity), smul_eq_mul, gammaPDFReal, if_pos (by positivity), B_E,
    Real.mul_rpow hq.le he.le, ← Real.exp_mul, Real.one_rpow, Real.rpow_sub_one hq.ne']
  rw [show Real.exp (r * y - q * Real.exp y) =
      Real.exp y * Real.exp (y * (r - 1)) * Real.exp (-(1 * (q * Real.exp y))) by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring]
  field_simp

lemma B_w_sub {τ q : ℝ} (hτ : 0 < τ) (hq : 0 < q) (y : ℝ) :
    (2 * q - 2 * (q * Real.exp y)) / Real.sqrt (2 * τ * (q * Real.exp y)) =
      -(4 * q / Real.sqrt (2 * τ * q) * Real.sinh (y / 2)) := by
  have he : Real.exp y = Real.exp (y / 2) * Real.exp (y / 2) := by
    rw [← Real.exp_add]; ring_nf
  have hs : Real.sqrt (2 * τ * (q * Real.exp y)) = Real.sqrt (2 * τ * q) * Real.exp (y / 2) := by
    rw [show 2 * τ * (q * Real.exp y) = (2 * τ * q) * Real.exp (y / 2) ^ 2 by rw [sq, ← he]; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos _).le]
  have h1 := Real.exp_pos (y / 2)
  have h2 : 0 < Real.sqrt (2 * τ * q) := Real.sqrt_pos.2 (by positivity)
  rw [hs, Real.sinh_eq, he, Real.exp_neg]
  field_simp
  ring

lemma B_deriv_exp {q : ℝ} :
    ∀ y ∈ (univ : Set ℝ), HasDerivWithinAt (fun y => q * Real.exp y) (q * Real.exp y) univ y :=
  fun y _ => ((Real.hasDerivAt_exp y).const_mul q).hasDerivWithinAt

lemma B_injOn_exp {q : ℝ} (hq : 0 < q) : InjOn (fun y => q * Real.exp y) univ :=
  fun a _ b _ h => Real.exp_injective (mul_left_cancel₀ hq.ne' h)

lemma B_E_integrable {r q : ℝ} (hr : 0 < r) (hq : 0 < q) : Integrable (B_E r q) := by
  have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ B_deriv_exp
    (B_injOn_exp hq) (gammaPDFReal r 1)).1
  rw [B_image_exp hq] at h
  have h' := (h (B1_integrable_pdf hr one_pos).integrableOn)
  rw [integrableOn_univ] at h'
  simp_rw [B_pdf_sub hq] at h'
  have hK : q ^ r / Real.Gamma r ≠ 0 :=
    (div_pos (Real.rpow_pos_of_pos hq r) (Real.Gamma_pos_of_pos hr)).ne'
  refine (h'.const_mul (q ^ r / Real.Gamma r)⁻¹).congr (ae_of_all _ fun y => ?_)
  simp only
  rw [← mul_assoc, inv_mul_cancel₀ hK, one_mul]

/-- The pairing identity: `F(2q) - 1/2 = (q^r/Γ(r)) ∫_{y>0} D(y) g(c sinh(y/2)) dy`,
`c = 4q/√(2τq)`. -/
lemma B_mix_cdf_pair {r τ q : ℝ} (hr : 0 < r) (hτ : 0 < τ) (hq : 0 < q) :
    (B_mix r τ).real (Iic (2 * q)) =
      1 / 2 + q ^ r / Real.Gamma r * B_P r q (4 * q / Real.sqrt (2 * τ * q)) := by
  rw [B_mix_cdf hr hτ]
  congr 1
  set c := 4 * q / Real.sqrt (2 * τ * q) with hc
  set F : ℝ → ℝ := fun x => gammaPDFReal r 1 x * B_g ((2 * q - 2 * x) / Real.sqrt (2 * τ * x))
    with hF
  have step1 : ∫ x, F x = ∫ x in Ioi 0, F x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      B_fg_zero (not_lt.1 hx)).symm
  have step3 := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ B_deriv_exp
    (B_injOn_exp hq) F
  rw [B_image_exp hq, Measure.restrict_univ] at step3
  set h : ℝ → ℝ := fun y => B_E r q y * B_g (-(c * Real.sinh (y / 2))) with hh
  have step4 : ∀ y, |q * Real.exp y| • F (q * Real.exp y) = q ^ r / Real.Gamma r * h y := by
    intro y
    simp only [hF, hh, smul_eq_mul]
    rw [← mul_assoc, ← smul_eq_mul (a := |q * Real.exp y|), B_pdf_sub hq, B_w_sub hτ hq, mul_assoc]
  simp_rw [step4] at step3
  rw [integral_const_mul] at step3
  have hE := B_E_integrable hr hq
  have hhint : Integrable h := by
    refine hE.mono' ((B_E_cont r q).mul (B_g_cont.comp (by fun_prop))).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    have := B_g_abs_le (-(c * Real.sinh (y / 2)))
    have hE0 : 0 < B_E r q y := Real.exp_pos _
    simp only [hh]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hE0]
    nlinarith [abs_nonneg (B_g (-(c * Real.sinh (y / 2))))]
  have step5 := intervalIntegral.integral_Iic_add_Ioi (b := 0) hhint.integrableOn hhint.integrableOn
  have step6 := integral_comp_neg_Ioi 0 h
  rw [neg_zero] at step6
  have hneg : IntegrableOn (fun y => h (-y)) (Ioi 0) := hhint.comp_neg.integrableOn
  have step7 : ∫ y in Ioi (0 : ℝ), (h (-y) + h y) = B_P r q c := by
    rw [B_P]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    simp only [hh, B_D]
    rw [neg_div, Real.sinh_neg, mul_neg, neg_neg, B_g_neg]
    ring
  rw [integral_add hneg hhint.integrableOn, step6] at step7
  rw [step1, step3, ← step5, step7]

end Bpiece



/-! ### Piece B -/

open Bpiece in
/-- Piece B (Theorem 2.2 of Gaunt-Ouimet, Conjecture 3.3 of Gaunt-Merkle). -/
theorem B_conj33 (r : ℝ) (hr : 0 < r) :
    StrictAntiOn (fun a => median (linearGamma r a (2 - a))) (Ioi 2) := by
  have hmix : ∀ a : ℝ, 2 < a → linearGamma r a (2 - a) = B_mix r ((a - 1) ^ 2 - 1) := by
    intro a ha
    have h := B1_mixture r (a - 1) hr (by linarith)
    rw [show 1 + (a - 1) = a by ring, show 1 - (a - 1) = 2 - a by ring] at h
    rw [h]; rfl
  have hγ := isProbabilityMeasure_gammaMeasure hr one_pos
  have hP : ∀ τ, IsProbabilityMeasure (B_mix r τ) := fun τ =>
    Measure.isProbabilityMeasure_map (B_mix_meas τ).aemeasurable
  intro a₁ ha₁ a₂ ha₂ h12
  simp only [mem_Ioi] at ha₁ ha₂
  simp only
  rw [hmix a₁ ha₁, hmix a₂ ha₂]
  set τ₁ := (a₁ - 1) ^ 2 - 1 with hτ₁def
  set τ₂ := (a₂ - 1) ^ 2 - 1 with hτ₂def
  have hτ₁ : 0 < τ₁ := by nlinarith
  have hτ12 : τ₁ < τ₂ := by nlinarith
  have hτ₂ : 0 < τ₂ := by linarith
  set M := median (B_mix r τ₁) with hMdef
  -- the median is positive
  have hM : 0 < M := by
    apply lt_median_of_lt_half (B_mix r τ₁)
    rw [B_mix_cdf hr hτ₁]
    have hw : Measurable fun x : ℝ => (0 - 2 * x) / Real.sqrt (2 * τ₁ * x) := by fun_prop
    have hint := B_int_fg hr _ hw
    have hpos : 0 < ∫ x, -(gammaPDFReal r 1 x * B_g ((0 - 2 * x) / Real.sqrt (2 * τ₁ * x))) := by
      have hlt : ∀ x : ℝ, 0 < x →
          0 < -(gammaPDFReal r 1 x * B_g ((0 - 2 * x) / Real.sqrt (2 * τ₁ * x))) := by
        intro x hx
        have h1 := gammaPDFReal_pos hr one_pos hx
        have h2 : B_g ((0 - 2 * x) / Real.sqrt (2 * τ₁ * x)) < 0 :=
          B_g_neg_of_neg (div_neg_of_neg_of_pos (by linarith) (Real.sqrt_pos.2 (by positivity)))
        nlinarith
      have hint' : Integrable
          (fun x => -(gammaPDFReal r 1 x * B_g ((0 - 2 * x) / Real.sqrt (2 * τ₁ * x)))) := hint.neg
      rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x => ?_) hint']
      · calc (0 : ENNReal) < volume (Ioi (0 : ℝ)) := by simp
          _ ≤ _ := measure_mono fun x hx => (hlt x hx).ne'
      · rcases le_or_gt x 0 with hx | hx
        · simp only [Pi.zero_apply]; rw [B_fg_zero hx, neg_zero]
        · exact (hlt x hx).le
    rw [integral_neg] at hpos
    linarith
  have hq : 0 < M / 2 := by linarith
  have hK : 0 < (M / 2) ^ r / Real.Gamma r :=
    div_pos (Real.rpow_pos_of_pos hq r) (Real.Gamma_pos_of_pos hr)
  have hc₁ := B_mix_cdf_pair hr hτ₁ hq
  have hc₂ := B_mix_cdf_pair hr hτ₂ hq
  rw [show 2 * (M / 2) = M by ring] at hc₁ hc₂
  have h1 : 0 ≤ B_P r (M / 2) (4 * (M / 2) / Real.sqrt (2 * τ₁ * (M / 2))) := by
    have := half_le_cdf_median (B_mix r τ₁)
    rw [← hMdef, hc₁] at this
    have : 0 ≤ (M / 2) ^ r / Real.Gamma r *
        B_P r (M / 2) (4 * (M / 2) / Real.sqrt (2 * τ₁ * (M / 2))) := by linarith
    exact nonneg_of_mul_nonneg_right (by linarith) hK
  have hs₁ : 0 < Real.sqrt (2 * τ₁ * (M / 2)) := Real.sqrt_pos.2 (by positivity)
  have hcc : 4 * (M / 2) / Real.sqrt (2 * τ₂ * (M / 2)) <
      4 * (M / 2) / Real.sqrt (2 * τ₁ * (M / 2)) :=
    div_lt_div_of_pos_left (by positivity) hs₁
      (Real.sqrt_lt_sqrt (by positivity) (by nlinarith))
  have h2 := B_P_pos hr hq (div_pos (by positivity) (Real.sqrt_pos.2 (by positivity))) hcc
    (B_E_integrable hr hq) h1
  apply median_lt_of_half_lt (B_mix r τ₂) (B_mix_atom hτ₂ M)
  rw [hc₂]
  have := mul_pos hK h2
  linarith




/-! Pieces A (A_conj32) and D (D_mckay), lane 3, using A3_betaGamma and A1_schur. -/

/-! ## Lane 3: gamma facts, then pieces A and D. -/

open scoped Pointwise

instance ad_sFinite_gamma (k r : ℝ) : SFinite (gammaMeasure k r) := by
  unfold gammaMeasure; infer_instance

lemma ad_isProb_gamma {k : ℝ} (hk : 0 < k) : IsProbabilityMeasure (gammaMeasure k 1) :=
  isProbabilityMeasure_gammaMeasure hk one_pos

lemma ad_isProb_lg {k : ℝ} (hk : 0 < k) (a b : ℝ) : IsProbabilityMeasure (linearGamma k a b) := by
  have := ad_isProb_gamma hk
  unfold linearGamma
  exact Measure.isProbabilityMeasure_map (by fun_prop)

lemma ad_gamma_singleton (k t : ℝ) : gammaMeasure k 1 {t} = 0 :=
  withDensity_absolutelyContinuous _ _ (measure_singleton t)

lemma ad_gamma_Iic_zero (k : ℝ) : gammaMeasure k 1 (Iic 0) = 0 := by
  rw [← Iio_union_right]
  refine measure_union_null ?_ (ad_gamma_singleton k 0)
  rw [gammaMeasure, withDensity_apply _ measurableSet_Iio]
  exact setLIntegral_eq_zero measurableSet_Iio (fun x (hx : x < 0) => gammaPDF_of_neg hx)

lemma ad_lg_symm (k a b : ℝ) : linearGamma k a b = linearGamma k b a := by
  unfold linearGamma
  conv_lhs => rw [← Measure.prod_swap]
  rw [Measure.map_map (by fun_prop) measurable_swap]
  congr 1; funext p; simp [Function.comp, add_comm]

lemma ad_lg_scale (k a b c : ℝ) :
    linearGamma k (c * a) (c * b) = (linearGamma k a b).map (c * ·) := by
  unfold linearGamma
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext p; simp only [Function.comp]; ring

lemma ad_cdf_map_mul (μ : Measure ℝ) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    (μ.map (c * ·)).real (Iic t) = μ.real (Iic (t / c)) := by
  rw [Measure.real, Measure.map_apply (by fun_prop) measurableSet_Iic, Measure.real]
  congr 2; ext x; simp [le_div_iff₀ hc, mul_comm]

lemma ad_lg_singleton (k a b t : ℝ) (hb : b ≠ 0) : linearGamma k a b {t} = 0 := by
  unfold linearGamma
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton t),
    Measure.prod_apply ((measurableSet_singleton t).preimage (by fun_prop))]
  have : ∀ x, gammaMeasure k 1 (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ => a * p.1 + b * p.2) ⁻¹' {t})) = 0 :=
    fun x => measure_mono_null (fun y hy => by
      simp only [mem_preimage, mem_singleton_iff] at hy ⊢
      rw [eq_div_iff hb]; linarith) (ad_gamma_singleton k ((t - a * x) / b))
  simp [this]

lemma ad_lg_Iic_zero (k a b : ℝ) (ha : 0 < a) (hb : 0 < b) : linearGamma k a b (Iic 0) = 0 := by
  unfold linearGamma
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
  refine measure_mono_null (t := (Iic 0 ×ˢ univ) ∪ (univ ×ˢ Iic 0)) ?_ ?_
  · intro p hp
    simp only [mem_preimage, mem_Iic] at hp
    by_contra h
    simp only [mem_union, mem_prod, mem_Iic, mem_univ, and_true, true_and, not_or, not_le] at h
    nlinarith [mul_pos ha h.1, mul_pos hb h.2]
  · refine measure_union_null ?_ ?_
    · rw [Measure.prod_prod, ad_gamma_Iic_zero, zero_mul]
    · rw [Measure.prod_prod, ad_gamma_Iic_zero, mul_zero]

lemma ad_lg_one_one {k : ℝ} (hk : 0 < k) : linearGamma k 1 1 = gammaMeasure (2 * k) 1 := by
  have h := congrArg (Measure.map Prod.fst) (A3_betaGamma k hk)
  have := isProbabilityMeasureBeta hk hk
  rw [Measure.map_map measurable_fst (by fun_prop), Measure.map_fst_prod, measure_univ,
    one_smul] at h
  rw [← h, linearGamma]; congr 1; funext p; simp

lemma ad_log_ineq {s : ℝ} (hs : 1 ≤ s) : 2 * Real.log s ≤ s - s⁻¹ := by
  have h0 : 0 ≤ Real.log s := Real.log_nonneg hs
  have := Real.self_le_sinh_iff.2 h0
  rw [Real.sinh_log (by linarith)] at this
  linarith

lemma ad_pointwise {k x : ℝ} (hk : 0 < k) (hx : 0 < x) (hxk : x < k) :
    k ^ 2 * (x ^ 2)⁻¹ * ((k ^ 2 * x⁻¹) ^ (k - 1) * Real.exp (-(k ^ 2 * x⁻¹))) ≤
      x ^ (k - 1) * Real.exp (-x) := by
  have hs : 1 < k / x := (one_lt_div hx).2 hxk
  have hs0 : 0 < k / x := by positivity
  have e1 : k ^ 2 * (x ^ 2)⁻¹ = (k / x) ^ 2 := by rw [div_pow, div_eq_mul_inv]
  have e2 : k ^ 2 * x⁻¹ = x * (k / x) ^ 2 := by field_simp
  have e3 : (x * (k / x) ^ 2) ^ (k - 1) = x ^ (k - 1) * ((k / x) ^ 2) ^ (k - 1) :=
    Real.mul_rpow hx.le (by positivity)
  have e4 : (k / x) ^ 2 * ((k / x) ^ 2) ^ (k - 1) = Real.exp (Real.log ((k / x) ^ 2) * k) := by
    rw [← Real.rpow_def_of_pos (by positivity)]
    have := Real.rpow_add (show (0 : ℝ) < (k / x) ^ 2 by positivity) 1 (k - 1)
    rw [Real.rpow_one, show (1 : ℝ) + (k - 1) = k by ring] at this
    rw [this]
  have hlog := ad_log_ineq hs.le
  have e5 : Real.log ((k / x) ^ 2) = 2 * Real.log (k / x) := by rw [Real.log_pow]; norm_num
  have key : Real.log ((k / x) ^ 2) * k + -(k ^ 2 * x⁻¹) ≤ -x := by
    rw [e5]
    have h1 : k * (k / x) = k ^ 2 * x⁻¹ := by field_simp
    have h2 : k * (k / x)⁻¹ = x := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left hlog hk.le]
  calc k ^ 2 * (x ^ 2)⁻¹ * ((k ^ 2 * x⁻¹) ^ (k - 1) * Real.exp (-(k ^ 2 * x⁻¹)))
      = x ^ (k - 1) * Real.exp (Real.log ((k / x) ^ 2) * k + -(k ^ 2 * x⁻¹)) := by
        have e23 : (k ^ 2 * x⁻¹) ^ (k - 1) = x ^ (k - 1) * ((k / x) ^ 2) ^ (k - 1) := by
          rw [e2, e3]
        rw [e1, e23, Real.exp_add, ← e4]
        ring
    _ ≤ x ^ (k - 1) * Real.exp (-x) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 key) (by positivity)

/-- `G_k(k) ≥ 1/2` (Gaunt-Ouimet, first step of Lemma 3.2, with `y = k²/x`). -/
lemma ad_gamma_half {k : ℝ} (hk : 0 < k) : 1 / 2 ≤ (gammaMeasure k 1).real (Iic k) := by
  have := ad_isProb_gamma hk
  have himg : (fun x : ℝ => k ^ 2 * x⁻¹) '' Ioo 0 k = Ioi k := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx0, hxk⟩, rfl⟩
      show k < k ^ 2 * x⁻¹
      rw [ ← div_eq_mul_inv, lt_div_iff₀ hx0]; nlinarith
    · intro hy
      rw [mem_Ioi] at hy
      have hy0 : 0 < y := by linarith
      refine ⟨k ^ 2 * y⁻¹, ⟨by positivity, ?_⟩, ?_⟩
      · rw [← div_eq_mul_inv, div_lt_iff₀ hy0]; nlinarith
      · field_simp
  have hinj : InjOn (fun x : ℝ => k ^ 2 * x⁻¹) (Ioo 0 k) := by
    intro x _ y _ hxy
    have hk2 : k ^ 2 ≠ 0 := by positivity
    exact inv_injective (mul_left_cancel₀ hk2 hxy)
  have hder : ∀ x ∈ Ioo 0 k, HasDerivWithinAt (fun x : ℝ => k ^ 2 * x⁻¹)
      (k ^ 2 * (-(x ^ 2)⁻¹)) (Ioo 0 k) x := fun x hx =>
    ((hasDerivAt_inv (ne_of_gt hx.1)).const_mul (k ^ 2)).hasDerivWithinAt
  have key : gammaMeasure k 1 (Ioi k) ≤ gammaMeasure k 1 (Iic k) := by
    calc gammaMeasure k 1 (Ioi k) = ∫⁻ y in Ioi k, gammaPDF k 1 y :=
          withDensity_apply _ measurableSet_Ioi
      _ = ∫⁻ x in Ioo 0 k, ENNReal.ofReal |k ^ 2 * (-(x ^ 2)⁻¹)| *
            gammaPDF k 1 (k ^ 2 * x⁻¹) := by
          rw [← himg]
          exact lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hder hinj _
      _ ≤ ∫⁻ x in Ioo 0 k, gammaPDF k 1 x := by
          refine setLIntegral_mono' measurableSet_Ioo (fun x hx => ?_)
          have hx0 := hx.1
          rw [gammaPDF_of_nonneg (by positivity), gammaPDF_of_nonneg hx0.le,
            ← ENNReal.ofReal_mul (abs_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hG := Real.Gamma_pos_of_pos hk
          have hp := ad_pointwise hk hx0 hx.2
          rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < k ^ 2),
            abs_of_pos (by positivity : (0 : ℝ) < (x ^ 2)⁻¹)]
          simp only [Real.one_rpow, one_mul]
          calc k ^ 2 * (x ^ 2)⁻¹ * (1 / Real.Gamma k * (k ^ 2 * x⁻¹) ^ (k - 1) *
                Real.exp (-(k ^ 2 * x⁻¹)))
              = 1 / Real.Gamma k * (k ^ 2 * (x ^ 2)⁻¹ * ((k ^ 2 * x⁻¹) ^ (k - 1) *
                Real.exp (-(k ^ 2 * x⁻¹)))) := by ring
            _ ≤ 1 / Real.Gamma k * (x ^ (k - 1) * Real.exp (-x)) :=
                mul_le_mul_of_nonneg_left hp (by positivity)
            _ = 1 / Real.Gamma k * x ^ (k - 1) * Real.exp (-x) := by ring
      _ ≤ ∫⁻ x in Iic k, gammaPDF k 1 x := lintegral_mono_set (fun x hx => le_of_lt hx.2)
      _ = gammaMeasure k 1 (Iic k) := (withDensity_apply _ measurableSet_Iic).symm
  have htot : (gammaMeasure k 1).real (Iic k) + (gammaMeasure k 1).real (Ioi k) = 1 := by
    rw [← measureReal_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi, Iic_union_Ioi,
      probReal_univ]
  have hle : (gammaMeasure k 1).real (Ioi k) ≤ (gammaMeasure k 1).real (Iic k) :=
    ENNReal.toReal_mono (measure_ne_top _ _) key
  linarith

lemma ad_median_map_mul (μ : Measure ℝ) [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 < c) :
    median (μ.map (c * ·)) = c * median μ := by
  unfold median
  have : {x : ℝ | 1 / 2 ≤ (μ.map (c * ·)).real (Iic x)} = c • {y : ℝ | 1 / 2 ≤ μ.real (Iic y)} := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne']
    simp only [mem_ofPred_eq, ad_cdf_map_mul μ hc, smul_eq_mul, div_eq_inv_mul]
  rw [this, Real.sInf_smul_of_nonneg hc.le, smul_eq_mul]

lemma ad_gamma_scale {k c : ℝ} (hc : 0 < c) :
    gammaMeasure k c⁻¹ = (gammaMeasure k 1).map (c * ·) := by
  ext S hS
  have hS' : MeasurableSet ((c * ·) ⁻¹' S) := hS.preimage (by fun_prop)
  rw [Measure.map_apply (by fun_prop) hS, gammaMeasure, gammaMeasure, withDensity_apply _ hS,
    withDensity_apply _ hS', ← lintegral_indicator hS, ← lintegral_indicator hS',
    a3_lintegral_scale _ hc.ne', abs_of_pos hc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1; funext x
  by_cases hx : c * x ∈ S
  · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ (c * ·) ⁻¹' S from hx)]
    simp only [gammaPDF, gammaPDFReal]
    rcases le_or_gt 0 x with h0 | h0
    · rw [if_pos (by positivity), if_pos h0, ← ENNReal.ofReal_mul hc.le]
      congr 1
      rw [Real.mul_rpow hc.le h0, Real.inv_rpow hc.le, Real.one_rpow, Real.rpow_sub_one hc.ne',
        inv_mul_cancel_left₀ hc.ne', one_mul]
      have : 0 < c ^ k := Real.rpow_pos_of_pos hc k
      field_simp
    · rw [if_neg (by nlinarith), if_neg (not_le.2 h0)]; simp
  · rw [indicator_of_notMem hx, indicator_of_notMem (show x ∉ (c * ·) ⁻¹' S from hx)]; simp

lemma ad_lg_half_eq {k : ℝ} (hk : 0 < k) :
    linearGamma k (1 / 2) (1 - 1 / 2) = (gammaMeasure (2 * k) 1).map ((1 / 2) * ·) := by
  have := ad_lg_scale k 1 1 (1 / 2)
  rw [ad_lg_one_one hk, mul_one] at this
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← this]

lemma ad_N_bounds {k q : ℝ} (hk : 0 < k) (hq : 1 / 2 ≤ q) (hq1 : q < 1) :
    0 < median (linearGamma k q (1 - q)) ∧ median (linearGamma k q (1 - q)) ≤ k := by
  have := ad_isProb_lg hk q (1 - q)
  have := ad_isProb_gamma (show 0 < 2 * k by linarith)
  constructor
  · refine lt_median_of_lt_half _ ?_
    rw [Measure.real, ad_lg_Iic_zero k q (1 - q) (by linarith) (by linarith)]; norm_num
  · refine median_le_of_half_le _ ?_
    have hhalf : 1 / 2 ≤ (linearGamma k (1 / 2) (1 - 1 / 2)).real (Iic k) := by
      rw [ad_lg_half_eq hk, ad_cdf_map_mul _ (by norm_num), show k / (1 / 2) = 2 * k by ring]
      exact ad_gamma_half (by linarith)
    rcases eq_or_lt_of_le hq with h | h
    · rw [← h]; exact hhalf
    · exact hhalf.trans (A1_schur k (1 / 2) q k hk le_rfl h hq1 hk le_rfl).le

lemma ad_N_strictAnti {k : ℝ} (hk : 0 < k) :
    StrictAntiOn (fun q => median (linearGamma k q (1 - q))) (Ico (1 / 2) 1) := by
  intro p hp q hq hpq
  have := ad_isProb_lg hk q (1 - q)
  have := ad_isProb_lg hk p (1 - p)
  obtain ⟨h0, hk'⟩ := ad_N_bounds hk hp.1 hp.2
  have h1 := half_le_cdf_median (linearGamma k p (1 - p))
  have h2 := A1_schur k p q (median (linearGamma k p (1 - p))) hk hp.1 hpq hq.2 h0 hk'
  exact median_lt_of_half_lt _ (ad_lg_singleton k q (1 - q) _ (by linarith [hq.2]))
    (lt_of_le_of_lt h1 h2)

lemma ad_tendsto_cdf {k : ℝ} (hk : 0 < k) (u : ℝ) :
    Tendsto (fun q => (linearGamma k q (1 - q)).real (Iic u)) (𝓝[<] 1)
      (𝓝 ((gammaMeasure k 1).real (Iic u))) := by
  have := ad_isProb_gamma hk
  have hF : ∀ q : ℝ, Measurable (fun p : ℝ × ℝ => q * p.1 + (1 - q) * p.2) := fun q => by
    fun_prop
  have key : Tendsto (fun q => ((gammaMeasure k 1).prod (gammaMeasure k 1))
      ((fun p : ℝ × ℝ => q * p.1 + (1 - q) * p.2) ⁻¹' Iic u)) (𝓝[<] 1)
      (𝓝 (((gammaMeasure k 1).prod (gammaMeasure k 1)) (Prod.fst ⁻¹' Iic u))) := by
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _
      (measurableSet_Iic.preimage measurable_fst) (fun q => measurableSet_Iic.preimage (hF q)) ?_
    have hae : ∀ᵐ p ∂((gammaMeasure k 1).prod (gammaMeasure k 1)), p.1 ≠ u := by
      rw [ae_iff]
      simp only [ne_eq, not_not]
      have : {a : ℝ × ℝ | a.1 = u} = Prod.fst ⁻¹' {u} := rfl
      rw [this, ← Measure.map_apply measurable_fst (measurableSet_singleton u),
        Measure.map_fst_prod]
      simp [ad_gamma_singleton]
    filter_upwards [hae] with p hp
    have hc : Tendsto (fun q : ℝ => q * p.1 + (1 - q) * p.2) (𝓝[<] 1) (𝓝 p.1) := by
      have : Tendsto (fun q : ℝ => q * p.1 + (1 - q) * p.2) (𝓝 1)
          (𝓝 (1 * p.1 + (1 - 1) * p.2)) := (by fun_prop : Continuous
            (fun q : ℝ => q * p.1 + (1 - q) * p.2)).tendsto 1
      simpa using this.mono_left nhdsWithin_le_nhds
    rcases lt_or_gt_of_ne hp with h | h
    · filter_upwards [hc.eventually (eventually_lt_nhds h)] with q hq
      simp only [mem_preimage, mem_Iic]; constructor <;> intro <;> linarith
    · filter_upwards [hc.eventually (eventually_gt_nhds h)] with q hq
      simp only [mem_preimage, mem_Iic]; constructor <;> intro <;> linarith
  have e1 : ∀ q, (linearGamma k q (1 - q)).real (Iic u) = (((gammaMeasure k 1).prod
      (gammaMeasure k 1)) ((fun p : ℝ × ℝ => q * p.1 + (1 - q) * p.2) ⁻¹' Iic u)).toReal := by
    intro q; rw [linearGamma, Measure.real, Measure.map_apply (hF q) measurableSet_Iic]
  have e2 : (gammaMeasure k 1).real (Iic u) = (((gammaMeasure k 1).prod (gammaMeasure k 1))
      (Prod.fst ⁻¹' Iic u)).toReal := by
    rw [← Measure.map_apply measurable_fst measurableSet_Iic, Measure.map_fst_prod]
    simp [Measure.real]
  simp_rw [e1, e2]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp key

lemma ad_cdf_median_le {μ : Measure ℝ} [IsProbabilityMeasure μ] (h0 : μ {median μ} = 0) :
    μ.real (Iic (median μ)) ≤ 1 / 2 := by
  by_contra h
  exact lt_irrefl _ (median_lt_of_half_lt μ h0 (not_le.1 h))

lemma ad_gamma_median_lt {k q : ℝ} (hk : 0 < k) (hq : 1 / 2 ≤ q) (hq1 : q < 1) :
    median (gammaMeasure k 1) < median (linearGamma k q (1 - q)) := by
  have := ad_isProb_gamma hk
  have := ad_isProb_lg hk q (1 - q)
  have hu0 : 0 < median (gammaMeasure k 1) :=
    lt_median_of_lt_half _ (by rw [Measure.real, ad_gamma_Iic_zero]; norm_num)
  have huk : median (gammaMeasure k 1) ≤ k := median_le_of_half_le _ (ad_gamma_half hk)
  have hhalf := ad_cdf_median_le (ad_gamma_singleton k (median (gammaMeasure k 1)))
  have hqq' : q < (q + 1) / 2 := by linarith
  have hq'1 : (q + 1) / 2 < 1 := by linarith
  have hlt := A1_schur k q ((q + 1) / 2) _ hk hq hqq' hq'1 hu0 huk
  have hle : (linearGamma k ((q + 1) / 2) (1 - (q + 1) / 2)).real
      (Iic (median (gammaMeasure k 1))) ≤
      (gammaMeasure k 1).real (Iic (median (gammaMeasure k 1))) := by
    refine ge_of_tendsto (ad_tendsto_cdf hk _) ?_
    filter_upwards [Ioo_mem_nhdsLT hq'1] with q'' hq''
    exact (A1_schur k ((q + 1) / 2) q'' _ hk (by linarith) hq''.1 hq''.2 hu0 huk).le
  exact lt_median_of_lt_half _ (by linarith)

theorem A_conj32 (r : ℝ) (hr : 0 < r) :
    StrictMonoOn (fun a => median (linearGamma r a (2 - a))) (Ioo 0 1) ∧
    StrictAntiOn (fun a => median (linearGamma r a (2 - a))) (Ioo 1 2) := by
  have rep : ∀ q, median (linearGamma r (2 * q) (2 - 2 * q)) =
      2 * median (linearGamma r q (1 - q)) := by
    intro q
    have := ad_isProb_lg hr q (1 - q)
    rw [show 2 - 2 * q = 2 * (1 - q) by ring, ad_lg_scale, ad_median_map_mul _ two_pos]
  have rep1 : ∀ a, median (linearGamma r a (2 - a)) =
      2 * median (linearGamma r (1 - a / 2) (1 - (1 - a / 2))) := by
    intro a
    have := rep (1 - a / 2)
    rw [show 2 * (1 - a / 2) = 2 - a by ring, show 2 - (2 - a) = a by ring, ad_lg_symm] at this
    exact this
  have rep2 : ∀ a, median (linearGamma r a (2 - a)) =
      2 * median (linearGamma r (a / 2) (1 - a / 2)) := by
    intro a
    have := rep (a / 2)
    rw [show 2 * (a / 2) = a by ring] at this
    exact this
  have hN := ad_N_strictAnti hr
  constructor
  · intro a ha b hb hab
    simp only [rep1]
    have := hN (show 1 - b / 2 ∈ Ico (1 / 2) 1 from ⟨by linarith [hb.2], by linarith [hb.1]⟩)
      (show 1 - a / 2 ∈ Ico (1 / 2) 1 from ⟨by linarith [ha.2], by linarith [ha.1]⟩)
      (by linarith)
    simp only at this
    linarith
  · intro a ha b hb hab
    simp only [rep2]
    have := hN (show a / 2 ∈ Ico (1 / 2) 1 from ⟨by linarith [ha.1], by linarith [ha.2]⟩)
      (show b / 2 ∈ Ico (1 / 2) 1 from ⟨by linarith [hb.1], by linarith [hb.2]⟩)
      (by linarith)
    simp only at this
    linarith

theorem D_mckay (m φ : ℝ) (hm : -(1 / 2) < m) (hφ : 0 < φ) :
    StrictMonoOn (mcKayMedian m φ) (Ioi 1) ∧
    ∀ c : ℝ, 1 < c →
      median (gammaMeasure (m + 1 / 2) (2 * φ)⁻¹) < mcKayMedian m φ c ∧
      mcKayMedian m φ c < median (gammaMeasure (2 * m + 1) φ⁻¹) := by
  have hk : 0 < m + 1 / 2 := by linarith
  have hq : ∀ c : ℝ, 1 < c → 1 / 2 < (c + 1) / (2 * c) ∧ (c + 1) / (2 * c) < 1 := by
    intro c hc
    constructor
    · rw [lt_div_iff₀ (by linarith)]; linarith
    · rw [div_lt_iff₀ (by linarith)]; linarith
  have rep : ∀ c : ℝ, 1 < c → mcKayMedian m φ c =
      2 * φ * median (linearGamma (m + 1 / 2) ((c + 1) / (2 * c)) (1 - (c + 1) / (2 * c))) := by
    intro c hc
    have := ad_isProb_lg hk ((c + 1) / (2 * c)) (1 - (c + 1) / (2 * c))
    have hc0 : c ≠ 0 := by positivity
    unfold mcKayMedian
    rw [ad_lg_symm, show φ * (c + 1) / c = 2 * φ * ((c + 1) / (2 * c)) by field_simp,
      show φ * (c - 1) / c = 2 * φ * (1 - (c + 1) / (2 * c)) by field_simp; ring,
      ad_lg_scale, ad_median_map_mul _ (by positivity)]
  have hN := ad_N_strictAnti hk
  refine ⟨fun a ha b hb hab => ?_, fun c hc => ?_⟩
  · rw [rep a ha, rep b hb]
    have hqa := hq a ha
    have hqb := hq b hb
    have hba : (b + 1) / (2 * b) < (a + 1) / (2 * a) := by
      have ha0 : (0 : ℝ) < a := by linarith [mem_Ioi.1 ha]
      have hb0 : (0 : ℝ) < b := by linarith [mem_Ioi.1 hb]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have := hN ⟨hqb.1.le, hqb.2⟩ ⟨hqa.1.le, hqa.2⟩ hba
    simp only at this
    exact mul_lt_mul_of_pos_left this (by positivity)
  · obtain ⟨hq1, hq2⟩ := hq c hc
    have := ad_isProb_gamma hk
    have := ad_isProb_gamma (show 0 < 2 * m + 1 by linarith)
    rw [rep c hc]
    constructor
    · rw [ad_gamma_scale (by positivity), ad_median_map_mul _ (by positivity)]
      exact mul_lt_mul_of_pos_left (ad_gamma_median_lt hk hq1.le hq2) (by positivity)
    · have hlt := hN ⟨le_rfl, by norm_num⟩ ⟨hq1.le, hq2⟩ hq1
      simp only at hlt
      have hsum : median (linearGamma (m + 1 / 2) (1 / 2) (1 - 1 / 2)) =
          1 / 2 * median (gammaMeasure (2 * m + 1) 1) := by
        rw [ad_lg_half_eq hk, show 2 * (m + 1 / 2) = 2 * m + 1 by ring,
          ad_median_map_mul _ (by norm_num)]
      rw [ad_gamma_scale hφ, ad_median_map_mul _ hφ]
      rw [hsum] at hlt
      nlinarith

namespace CV

open scoped Pointwise

lemma gamma_prob {k : ℝ} (hk : 0 < k) : IsProbabilityMeasure (gammaMeasure k 1) :=
  isProbabilityMeasure_gammaMeasure hk one_pos

lemma lg_prob {k : ℝ} (hk : 0 < k) (a b : ℝ) : IsProbabilityMeasure (linearGamma k a b) := by
  haveI := gamma_prob hk
  unfold linearGamma
  exact Measure.isProbabilityMeasure_map (by fun_prop)

lemma median_map_mul (μ : Measure ℝ) [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 < c) :
    median (μ.map (fun x => c * x)) = c * median μ := by
  have hm : Measurable (fun x : ℝ => c * x) := by fun_prop
  have hset : {x : ℝ | 1 / 2 ≤ (μ.map (fun x => c * x)).real (Iic x)} =
      c • {y : ℝ | 1 / 2 ≤ μ.real (Iic y)} := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne']
    simp only [mem_setOf_eq, smul_eq_mul]
    rw [map_measureReal_apply hm measurableSet_Iic]
    have : (fun x => c * x) ⁻¹' Iic x = Iic (c⁻¹ * x) := by
      ext y
      simp only [mem_preimage, mem_Iic]
      rw [le_inv_mul_iff₀ hc]
    rw [this]
  unfold median
  rw [hset, Real.sInf_smul_of_nonneg hc.le, smul_eq_mul]

lemma lg_scale (k θ a b : ℝ) :
    linearGamma k (θ * a) (θ * b) = (linearGamma k a b).map (fun x => θ * x) := by
  unfold linearGamma
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext p
  simp only [Function.comp]
  ring

/-- `m a` is the median of `a X + (2 - a) Y`. -/
noncomputable def mm (k a : ℝ) : ℝ := median (linearGamma k a (2 - a))

/-- The parameter `a = 1 + √(θ² + σ²)/θ`. -/
noncomputable def ap (θ σ : ℝ) : ℝ := 1 + Real.sqrt (θ ^ 2 + σ ^ 2) / θ

lemma vg_eq {r θ σ : ℝ} (hr : 0 < r) (hθ : 0 < θ) :
    vgMedian r θ σ = θ * mm (r / 2) (ap θ σ) := by
  have hr2 := lg_scale (r / 2) θ (ap θ σ) (2 - ap θ σ)
  have e1 : θ * ap θ σ = Real.sqrt (θ ^ 2 + σ ^ 2) + θ := by
    unfold ap; field_simp; ring
  have e2 : θ * (2 - ap θ σ) = θ - Real.sqrt (θ ^ 2 + σ ^ 2) := by
    unfold ap; field_simp; ring
  rw [e1, e2] at hr2
  unfold vgMedian mm
  simp only
  rw [hr2]
  haveI := lg_prob (show 0 < r / 2 by linarith) (ap θ σ) (2 - ap θ σ)
  exact median_map_mul _ hθ

lemma ap_gt {θ σ : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) : 2 < ap θ σ := by
  unfold ap
  have : θ < Real.sqrt (θ ^ 2 + σ ^ 2) := by
    rw [Real.lt_sqrt hθ.le]; nlinarith
  have : 1 < Real.sqrt (θ ^ 2 + σ ^ 2) / θ := by rwa [one_lt_div hθ]
  linarith

lemma ap_strictMono {θ : ℝ} (hθ : 0 < θ) : StrictMonoOn (ap θ) (Ioi 0) := by
  intro x hx y hy hxy
  simp only [mem_Ioi] at hx hy
  unfold ap
  have : Real.sqrt (θ ^ 2 + x ^ 2) < Real.sqrt (θ ^ 2 + y ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have := div_lt_div_of_pos_right this hθ
  linarith

theorem part1 {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ) : StrictAntiOn (vgMedian r θ) (Ioi 0) := by
  intro x hx y hy hxy
  rw [vg_eq hr hθ, vg_eq hr hθ]
  have hB := B_conj33 (r / 2) (by linarith)
  have := hB (ap_gt hθ hx) (ap_gt hθ hy) (ap_strictMono hθ hx hy hxy)
  unfold mm
  exact mul_lt_mul_of_pos_left this hθ

lemma gamma_Iio {k : ℝ} : gammaMeasure k 1 (Iio 0) = 0 := by
  unfold gammaMeasure
  rw [withDensity_apply _ measurableSet_Iio]
  rw [setLIntegral_congr_fun measurableSet_Iio (fun x hx => gammaPDF_of_neg hx)]
  simp

lemma gamma_Ici {k : ℝ} (hk : 0 < k) : gammaMeasure k 1 (Ici 0) = 1 := by
  haveI := gamma_prob hk
  rw [← compl_Iio, prob_compl_eq_one_sub measurableSet_Iio, gamma_Iio]
  simp

/-- `m a ≤ a · Med Γ(k, 1)`: `a X + (2 - a) Y ≤ a X` when `a ≥ 2` and `Y ≥ 0`. -/
lemma mm_le {k a : ℝ} (hk : 0 < k) (ha : 2 ≤ a) :
    mm k a ≤ a * median (gammaMeasure k 1) := by
  haveI := gamma_prob hk
  haveI := lg_prob hk a (2 - a)
  apply median_le_of_half_le
  set s := median (gammaMeasure k 1)
  have hs := half_le_cdf_median (gammaMeasure k 1)
  unfold linearGamma
  rw [map_measureReal_apply (by fun_prop) measurableSet_Iic]
  have hsub : Iic s ×ˢ Ici (0 : ℝ) ⊆
      (fun p : ℝ × ℝ => a * p.1 + (2 - a) * p.2) ⁻¹' Iic (a * s) := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    simp only [mem_Iic, mem_Ici] at hx hy
    simp only [mem_preimage, mem_Iic]
    nlinarith
  have hm := measureReal_mono (μ := (gammaMeasure k 1).prod (gammaMeasure k 1)) hsub
  rw [measureReal_prod_prod] at hm
  have h1 : (gammaMeasure k 1).real (Ici 0) = 1 := by
    rw [measureReal_def, gamma_Ici hk]; simp
  rw [h1, mul_one] at hm
  linarith

end CV

namespace CV

lemma pdf_scale {k c y : ℝ} (hc : 0 < c) :
    gammaPDFReal k c⁻¹ (c * y) = c⁻¹ * gammaPDFReal k 1 y := by
  unfold gammaPDFReal
  by_cases hy : 0 ≤ y
  · have hcy : 0 ≤ c * y := mul_nonneg hc.le hy
    rw [if_pos hcy, if_pos hy, Real.mul_rpow hc.le hy, Real.inv_rpow hc.le]
    have hk1 : c ^ (k - 1) = c ^ k * c⁻¹ := by
      rw [Real.rpow_sub hc, Real.rpow_one, div_eq_mul_inv]
    rw [hk1]
    have : c⁻¹ * (c * y) = y := by field_simp
    rw [this, Real.one_rpow, one_mul]
    have hck : c ^ k ≠ 0 := (Real.rpow_pos_of_pos hc k).ne'
    field_simp
  · push_neg at hy
    have hcy : ¬ 0 ≤ c * y := by nlinarith
    rw [if_neg hcy, if_neg hy.not_ge, mul_zero]

lemma gamma_scale {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    gammaMeasure k c⁻¹ = (gammaMeasure k 1).map (fun x => c * x) := by
  haveI := gamma_prob hk
  haveI : IsProbabilityMeasure (gammaMeasure k c⁻¹) :=
    isProbabilityMeasure_gammaMeasure hk (inv_pos.2 hc)
  haveI : IsProbabilityMeasure ((gammaMeasure k 1).map (fun x => c * x)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  apply Measure.eq_of_cdf
  ext x
  rw [cdf_eq_real, cdf_eq_real, map_measureReal_apply (by fun_prop) measurableSet_Iic]
  have hpre : (fun x => c * x) ⁻¹' Iic x = Iic (x / c) := by
    ext y
    simp only [mem_preimage, mem_Iic]
    rw [le_div_iff₀ hc, mul_comm]
  rw [hpre, ← cdf_eq_real, ← cdf_eq_real, cdf_gammaMeasure_eq_integral hk (inv_pos.2 hc),
    cdf_gammaMeasure_eq_integral hk one_pos]
  rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic]
  have hpt : (Iic (x / c)).indicator (gammaPDFReal k 1) =
      fun y => c * (Iic x).indicator (gammaPDFReal k c⁻¹) (c * y) := by
    funext y
    simp only [indicator, mem_Iic]
    by_cases h : y ≤ x / c
    · have h' : c * y ≤ x := by rw [le_div_iff₀ hc] at h; linarith
      rw [if_pos h', if_pos h, pdf_scale hc]
      field_simp
    · have h' : ¬ c * y ≤ x := by
        intro h''; apply h; rw [le_div_iff₀ hc]; linarith
      rw [if_neg h', if_neg h, mul_zero]
  rw [hpt, integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.2 hc),
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

lemma mm_lt_two {k a : ℝ} (hk : 0 < k) (ha : 2 < a) :
    mm k a < 2 * median (gammaMeasure k 1) := by
  have hB := B_conj33 k hk
  set a2 := (2 + a) / 2
  have ha2 : 2 < a2 := by simp only [a2]; linarith
  have ha2a : a2 < a := by simp only [a2]; linarith
  have h1 : mm k a < mm k a2 := hB ha2 (show a ∈ Ioi 2 from ha) ha2a
  have h2 : mm k a2 ≤ 2 * median (gammaMeasure k 1) := by
    have hlim : Tendsto (fun b : ℝ => b * median (gammaMeasure k 1)) (𝓝[>] 2)
        (𝓝 (2 * median (gammaMeasure k 1))) :=
      ((continuous_id.mul continuous_const).tendsto 2).mono_left nhdsWithin_le_nhds
    apply ge_of_tendsto hlim
    have : Ioo 2 a2 ∈ 𝓝[>] (2 : ℝ) := Ioo_mem_nhdsGT ha2
    filter_upwards [this] with b hb
    have hb2 : mm k a2 < mm k b := hB (show b ∈ Ioi 2 from hb.1) (show a2 ∈ Ioi 2 from ha2) hb.2
    exact (hb2.le.trans (mm_le hk hb.1.le))
  linarith

theorem part3a {r θ σ : ℝ} (hr : 0 < r) (hθ : 0 < θ) (hσ : 0 < σ) :
    vgMedian r θ σ < median (gammaMeasure (r / 2) (2 * θ)⁻¹) := by
  have hk : 0 < r / 2 := by linarith
  rw [vg_eq hr hθ, gamma_scale hk (by linarith : (0:ℝ) < 2 * θ)]
  haveI := gamma_prob hk
  rw [median_map_mul _ (by linarith : (0:ℝ) < 2 * θ)]
  have := mm_lt_two hk (ap_gt hθ hσ)
  nlinarith

end CV

namespace CV

/-- Standard normal cdf. -/
noncomputable def Phi (x : ℝ) : ℝ := (gaussianReal 0 1).real (Iic x)

noncomputable def phi0 : ℝ := gaussianPDFReal 0 1 0

lemma phi0_pos : 0 < phi0 := gaussianPDFReal_pos _ _ _ one_ne_zero

lemma pdf_le (z : ℝ) : gaussianPDFReal 0 1 z ≤ phi0 := by
  unfold phi0 gaussianPDFReal
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.2
  have : 0 ≤ (z - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ)) := by positivity
  simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
    zero_div]
  have h2 : -(z ^ 2) / (2 * ((1 : NNReal) : ℝ)) = -(z ^ 2 / (2 * ((1 : NNReal) : ℝ))) := by ring
  rw [h2]
  simp only [sub_zero] at this
  linarith

lemma pdf_cont : Continuous (gaussianPDFReal 0 1) := by
  unfold gaussianPDFReal; fun_prop

lemma Phi_mono : Monotone Phi := by
  intro x y h
  unfold Phi
  exact measureReal_mono (Iic_subset_Iic.2 h)

lemma Phi_nonneg (x : ℝ) : 0 ≤ Phi x := measureReal_nonneg

lemma Phi_le_one (x : ℝ) : Phi x ≤ 1 := by
  unfold Phi; exact measureReal_le_one

lemma Ioc_eq (y x : ℝ) : (gaussianReal 0 1).real (Ioc y x) = ∫ z in Ioc y x, gaussianPDFReal 0 1 z := by
  rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc
      (fun z _ => gaussianPDFReal_nonneg _ _ _))]

lemma Phi_sub {x y : ℝ} (h : y ≤ x) : Phi x - Phi y = ∫ z in Ioc y x, gaussianPDFReal 0 1 z := by
  unfold Phi
  rw [← Ioc_eq, ← Iic_union_Ioc_eq_Iic h,
    measureReal_union (Set.disjoint_left.2 fun z hz hz' => by
      simp only [mem_Iic, mem_Ioc] at hz hz'; linarith) measurableSet_Ioc]
  ring

lemma Phi_eq (x : ℝ) : Phi x = Phi 0 + ∫ z in (0:ℝ)..x, gaussianPDFReal 0 1 z := by
  rcases le_total 0 x with h | h
  · rw [intervalIntegral.integral_of_le h, ← Phi_sub h]; ring
  · rw [intervalIntegral.integral_of_ge h, ← Phi_sub h]; ring

lemma Phi_zero : Phi 0 = 1 / 2 := by
  haveI := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hneg := gaussianReal_map_neg (μ := (0:ℝ)) (v := 1)
  rw [neg_zero] at hneg
  have h1 : (gaussianReal 0 1).real (Ici 0) = (gaussianReal 0 1).real (Iic 0) := by
    conv_lhs => rw [← hneg]
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ici]
    congr 1
    ext z; simp
  have h2 : (gaussianReal 0 1).real (Iic 0) + (gaussianReal 0 1).real (Ioi 0) = 1 := by
    rw [← measureReal_union (Set.disjoint_left.2 fun z hz hz' => by
      simp only [mem_Iic, mem_Ioi] at hz hz'; linarith) measurableSet_Ioi, Iic_union_Ioi]
    simp
  have h3 : (gaussianReal 0 1).real (Ioi 0) = (gaussianReal 0 1).real (Ici 0) := by
    rw [measureReal_def, measureReal_def, measure_congr Ioi_ae_eq_Ici]
  unfold Phi
  linarith

lemma Phi_deriv : HasDerivAt Phi phi0 0 := by
  have h := intervalIntegral.integral_hasDerivAt_right (f := gaussianPDFReal 0 1) (a := 0) (b := 0)
    (pdf_cont.intervalIntegrable _ _) (pdf_cont.stronglyMeasurableAtFilter _ _)
    pdf_cont.continuousAt
  have : Phi = fun x => Phi 0 + ∫ z in (0:ℝ)..x, gaussianPDFReal 0 1 z := funext Phi_eq
  rw [this]
  exact h.const_add _

lemma Phi_bound (x : ℝ) : |Phi x - 1 / 2| ≤ phi0 * |x| := by
  rw [← Phi_zero, Phi_eq x, add_sub_cancel_left]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x)
    (f := gaussianPDFReal 0 1) (C := phi0) (fun z _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]; exact pdf_le z)
  rw [Real.norm_eq_abs, sub_zero] at this
  exact this

/-- The key limit: `(E Φ(ε w) - 1/2)/ε → φ(0) E w` as `ε ↓ 0`. -/
lemma D_lim (ν : Measure ℝ) [IsProbabilityMeasure ν] (w : ℝ → ℝ) (hw : Integrable w ν) :
    Tendsto (fun ε => (∫ g, Phi (ε * w g) ∂ν - 1 / 2) / ε) (𝓝[>] 0)
      (𝓝 (phi0 * ∫ g, w g ∂ν)) := by
  have hmeas : ∀ ε : ℝ, AEStronglyMeasurable (fun g => Phi (ε * w g)) ν := fun ε =>
    (Phi_mono.measurable.comp_aemeasurable
      (hw.aestronglyMeasurable.aemeasurable.const_mul ε)).aestronglyMeasurable
  have hint : ∀ ε : ℝ, Integrable (fun g => Phi (ε * w g)) ν := fun ε =>
    Integrable.of_bound (hmeas ε) 1 (Eventually.of_forall fun g => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Phi_nonneg _)]; exact Phi_le_one _)
  have heq : ∀ ε : ℝ, (∫ g, Phi (ε * w g) ∂ν - 1 / 2) / ε =
      ∫ g, (Phi (ε * w g) - 1 / 2) / ε ∂ν := by
    intro ε
    rw [integral_div, integral_sub (hint ε) (integrable_const _), integral_const]
    simp
  simp_rw [heq]
  rw [← integral_const_mul]
  apply tendsto_integral_filter_of_dominated_convergence (fun g => phi0 * |w g|)
  · exact Eventually.of_forall fun ε => ((hint ε).sub (integrable_const _)).div_const _ |>.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    refine Eventually.of_forall fun g => ?_
    simp only [mem_Ioi] at hε
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hε, div_le_iff₀ hε]
    calc |Phi (ε * w g) - 1 / 2| ≤ phi0 * |ε * w g| := Phi_bound _
      _ = phi0 * |w g| * ε := by rw [abs_mul, abs_of_pos hε]; ring
  · exact (hw.abs.const_mul _)
  · refine Eventually.of_forall fun g => ?_
    have hd : HasDerivAt (fun ε : ℝ => Phi (ε * w g)) (phi0 * w g) 0 := by
      have h1 : HasDerivAt (fun ε : ℝ => ε * w g) (w g) 0 := by
        simpa using (hasDerivAt_id (0:ℝ)).mul_const (w g)
      have h2 : HasDerivAt Phi phi0 (0 * w g) := by rw [zero_mul]; exact Phi_deriv
      exact h2.comp 0 h1
    have := hd.tendsto_slope_zero_right
    simp only [zero_add, zero_mul, Phi_zero, smul_eq_mul] at this
    refine this.congr' (Eventually.of_forall fun ε => ?_)
    simp only
    ring

end CV

namespace CV

lemma gamma_ae_pos {k : ℝ} : ∀ᵐ g ∂(gammaMeasure k 1), 0 < g := by
  rw [ae_iff]
  have : {a : ℝ | ¬ 0 < a} = Iio 0 ∪ {0} := by
    ext a; simp only [mem_setOf_eq, not_lt, mem_union, mem_Iio, mem_singleton_iff]
    constructor
    · intro h; rcases h.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact h.le
      · exact h.le
  rw [this]
  apply le_antisymm _ (zero_le')
  calc gammaMeasure k 1 (Iio 0 ∪ {0}) ≤ gammaMeasure k 1 (Iio 0) + gammaMeasure k 1 {0} :=
        measure_union_le _ _
    _ = 0 := by
        rw [gamma_Iio]
        have hac : gammaMeasure k 1 ≪ volume := withDensity_absolutelyContinuous _ _
        rw [hac (Real.volume_singleton), add_zero]

lemma section_eq {A t g : ℝ} (hA : 1 < A) (hg : 0 < g) :
    Prod.mk g ⁻¹' ((fun p : ℝ × ℝ => 2 * p.1 + Real.sqrt (2 * (A ^ 2 - 1) * p.1) * p.2) ⁻¹' Iic t)
      = Iic ((Real.sqrt (A ^ 2 - 1))⁻¹ * ((t - 2 * g) / Real.sqrt (2 * g))) := by
  have hA1 : 0 < A ^ 2 - 1 := by nlinarith
  have hs : Real.sqrt (2 * (A ^ 2 - 1) * g) = Real.sqrt (A ^ 2 - 1) * Real.sqrt (2 * g) := by
    rw [show 2 * (A ^ 2 - 1) * g = (A ^ 2 - 1) * (2 * g) by ring, Real.sqrt_mul hA1.le]
  have hpos : 0 < Real.sqrt (A ^ 2 - 1) * Real.sqrt (2 * g) :=
    mul_pos (Real.sqrt_pos.2 hA1) (Real.sqrt_pos.2 (by linarith))
  ext n
  simp only [mem_preimage, mem_Iic]
  rw [hs]
  have : (Real.sqrt (A ^ 2 - 1))⁻¹ * ((t - 2 * g) / Real.sqrt (2 * g)) =
      (t - 2 * g) / (Real.sqrt (A ^ 2 - 1) * Real.sqrt (2 * g)) := by
    field_simp
  rw [this, le_div_iff₀ hpos]
  constructor <;> intro h <;> linarith

lemma cdf_formula {k A t : ℝ} (hk : 0 < k) (hA : 1 < A) :
    (linearGamma k (1 + A) (1 - A)).real (Iic t) =
      ∫ g, Phi ((Real.sqrt (A ^ 2 - 1))⁻¹ * ((t - 2 * g) / Real.sqrt (2 * g)))
        ∂(gammaMeasure k 1) := by
  haveI := gamma_prob hk
  have hmeas : Measurable (fun p : ℝ × ℝ => 2 * p.1 + Real.sqrt (2 * (A ^ 2 - 1) * p.1) * p.2) := by
    fun_prop
  have hS : MeasurableSet
      ((fun p : ℝ × ℝ => 2 * p.1 + Real.sqrt (2 * (A ^ 2 - 1) * p.1) * p.2) ⁻¹' Iic t) :=
    hmeas measurableSet_Iic
  rw [B1_mixture k A hk hA, map_measureReal_apply hmeas measurableSet_Iic, measureReal_def,
    Measure.prod_apply hS]
  rw [← integral_toReal (measurable_measure_prodMk_left hS).aemeasurable
    (Eventually.of_forall fun g => measure_lt_top _ _)]
  apply integral_congr_ae
  filter_upwards [gamma_ae_pos] with g hg
  rw [section_eq hA hg]
  rfl

end CV

namespace CV

lemma lint_gamma {k : ℝ} (hk : 0 < k) (f : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 < x → 0 ≤ f x) :
    ∫⁻ g, ENNReal.ofReal (f g) ∂(gammaMeasure k 1) =
      ∫⁻ x in Ioi 0, ENNReal.ofReal ((Real.Gamma k)⁻¹ * (Real.exp (-x) * x ^ (k - 1)) * f x) := by
  unfold gammaMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _
    (show Measurable (gammaPDF k 1) from (measurable_gammaPDFReal k 1).ennreal_ofReal)
    hf.ennreal_ofReal]
  have h1 : (fun x => (gammaPDF k 1 * fun g => ENNReal.ofReal (f g)) x) =
      (Ici (0:ℝ)).indicator (fun x => gammaPDF k 1 x * ENNReal.ofReal (f x)) := by
    funext x
    simp only [Pi.mul_apply, indicator, mem_Ici]
    split_ifs with h
    · rfl
    · rw [gammaPDF_of_neg (not_le.1 h), zero_mul]
  rw [h1, lintegral_indicator measurableSet_Ici, ← setLIntegral_congr Ioi_ae_eq_Ici]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro x hx
  simp only [mem_Ioi] at hx
  have hG := Real.Gamma_pos_of_pos hk
  simp only
  rw [gammaPDF_of_nonneg hx.le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.one_rpow, one_mul]
  field_simp

end CV

namespace CV

lemma mom_lint {k s : ℝ} (hk : 0 < k) (hks : 0 < k + s) :
    ∫⁻ g, ENNReal.ofReal (g ^ s) ∂(gammaMeasure k 1) =
      ENNReal.ofReal (Real.Gamma (k + s) / Real.Gamma k) := by
  rw [lint_gamma hk (fun x => x ^ s) (by fun_prop) (fun x hx => Real.rpow_nonneg hx.le _)]
  have hc : ∀ x ∈ Ioi (0:ℝ), ENNReal.ofReal ((Real.Gamma k)⁻¹ * (Real.exp (-x) * x ^ (k - 1)) * x ^ s)
      = ENNReal.ofReal ((Real.Gamma k)⁻¹ * (Real.exp (-x) * x ^ (k + s - 1))) := by
    intro x hx
    simp only [mem_Ioi] at hx
    congr 1
    rw [show k + s - 1 = (k - 1) + s by ring, Real.rpow_add hx]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hc]
  rw [← ofReal_integral_eq_lintegral_ofReal ((Real.GammaIntegral_convergent hks).const_mul _)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hG := Real.Gamma_pos_of_pos hk
        simp only [mem_Ioi] at hx
        exact mul_nonneg (inv_nonneg.2 hG.le) (mul_nonneg (Real.exp_pos _).le
          (Real.rpow_nonneg hx.le _)))]
  rw [integral_const_mul, ← Real.Gamma_eq_integral hks]
  congr 1
  ring

lemma mom {k s : ℝ} (hk : 0 < k) (hks : 0 < k + s) :
    Integrable (fun g => g ^ s) (gammaMeasure k 1) ∧
      ∫ g, g ^ s ∂(gammaMeasure k 1) = Real.Gamma (k + s) / Real.Gamma k := by
  have hnn : 0 ≤ᵐ[gammaMeasure k 1] fun g => g ^ s := by
    filter_upwards [gamma_ae_pos] with g hg using Real.rpow_nonneg hg.le _
  have hfin : ∫⁻ g, ENNReal.ofReal (g ^ s) ∂(gammaMeasure k 1) < ⊤ := by
    rw [mom_lint hk hks]; exact ENNReal.ofReal_lt_top
  have hint : Integrable (fun g => g ^ s) (gammaMeasure k 1) :=
    ⟨(by fun_prop : Measurable fun g : ℝ => g ^ s).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnn).2 hfin⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hint.aestronglyMeasurable, mom_lint hk hks,
    ENNReal.toReal_ofReal (div_nonneg (Real.Gamma_pos_of_pos hks).le
      (Real.Gamma_pos_of_pos hk).le)]

lemma mom_inf {k s : ℝ} (hk : 0 < k) (hks : k + s ≤ 0) :
    ∫⁻ g, ENNReal.ofReal (g ^ s) ∂(gammaMeasure k 1) = ⊤ := by
  rw [lint_gamma hk (fun x => x ^ s) (by fun_prop) (fun x hx => Real.rpow_nonneg hx.le _)]
  have hG := Real.Gamma_pos_of_pos hk
  have hInf : ∫⁻ x in Ioo (0:ℝ) 1, ENNReal.ofReal (x ^ (k + s - 1)) = ⊤ := by
    by_contra h
    have hint : IntegrableOn (fun x : ℝ => x ^ (k + s - 1)) (Ioo 0 1) := by
      refine ⟨(by fun_prop : Measurable fun x : ℝ => x ^ (k + s - 1)).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal ?_).2 (lt_top_iff_ne_top.2 h)⟩
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using Real.rpow_nonneg hx.1.le _
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff one_pos] at hint
    linarith
  apply eq_top_iff.2
  calc (⊤ : ENNReal) = ENNReal.ofReal ((Real.Gamma k)⁻¹ * Real.exp (-1)) *
        ∫⁻ x in Ioo (0:ℝ) 1, ENNReal.ofReal (x ^ (k + s - 1)) := by
        rw [hInf, ENNReal.mul_top]
        exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
    _ = ∫⁻ x in Ioo (0:ℝ) 1, ENNReal.ofReal ((Real.Gamma k)⁻¹ * Real.exp (-1) * x ^ (k + s - 1)) := by
        rw [← lintegral_const_mul _ (by fun_prop)]
        apply setLIntegral_congr_fun measurableSet_Ioo
        intro x hx
        simp only
        rw [← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ∫⁻ x in Ioo (0:ℝ) 1, ENNReal.ofReal ((Real.Gamma k)⁻¹ * (Real.exp (-x) * x ^ (k - 1)) * x ^ s) := by
        apply setLIntegral_mono' measurableSet_Ioo
        intro x hx
        simp only [mem_Ioo] at hx
        apply ENNReal.ofReal_le_ofReal
        rw [show k + s - 1 = (k - 1) + s by ring, Real.rpow_add hx.1]
        have h1 : Real.exp (-1) ≤ Real.exp (-x) := Real.exp_le_exp.2 (by linarith)
        have h2 : 0 ≤ x ^ (k - 1) * x ^ s := mul_nonneg (Real.rpow_nonneg hx.1.le _)
          (Real.rpow_nonneg hx.1.le _)
        have h3 : 0 ≤ (Real.Gamma k)⁻¹ := inv_nonneg.2 hG.le
        calc (Real.Gamma k)⁻¹ * Real.exp (-1) * (x ^ (k - 1) * x ^ s)
            = (Real.Gamma k)⁻¹ * (x ^ (k - 1) * x ^ s) * Real.exp (-1) := by ring
          _ ≤ (Real.Gamma k)⁻¹ * (x ^ (k - 1) * x ^ s) * Real.exp (-x) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg h3 h2)
          _ = _ := by ring
    _ ≤ _ := lintegral_mono_set Ioo_subset_Ioi_self

end CV

namespace CV

/-- `u_t(g) = (t - 2g)/√(2g)`. -/
noncomputable def uu (t g : ℝ) : ℝ := (t - 2 * g) / Real.sqrt (2 * g)

lemma meas_uu (t : ℝ) : Measurable (uu t) := by unfold uu; fun_prop

lemma sqrt2g {g : ℝ} (hg : 0 < g) : Real.sqrt (2 * g) = Real.sqrt 2 * g ^ (1 / 2 : ℝ) := by
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow g]

lemma uu_eq {t g : ℝ} (hg : 0 < g) :
    uu t g = t / Real.sqrt 2 * g ^ (-(1 / 2) : ℝ) - Real.sqrt 2 * g ^ (1 / 2 : ℝ) := by
  unfold uu
  rw [sqrt2g hg, Real.rpow_neg hg.le]
  have h2 : 0 < Real.sqrt 2 := by positivity
  have hq : 0 < g ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hg _
  have hsq : (g ^ (1 / 2 : ℝ)) ^ 2 = g := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hg.le]; norm_num
  have h22 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp
  nlinarith [hsq, h22]

lemma uu_eq' {t g : ℝ} (hg : 0 < g) : uu t g = t / Real.sqrt (2 * g) - Real.sqrt (2 * g) := by
  unfold uu
  have hs : 0 < Real.sqrt (2 * g) := Real.sqrt_pos.2 (by linarith)
  have : Real.sqrt (2 * g) ^ 2 = 2 * g := Real.sq_sqrt (by linarith)
  field_simp
  linarith

lemma uu_nonpos_arg {t g : ℝ} (hg : g ≤ 0) : uu t g = 0 := by
  unfold uu
  rw [Real.sqrt_eq_zero'.2 (by linarith), div_zero]

lemma Eu {k t : ℝ} (hk : 1 / 2 < k) :
    Integrable (uu t) (gammaMeasure k 1) ∧
      ∫ g, uu t g ∂(gammaMeasure k 1) =
        Real.Gamma (k - 1 / 2) / (Real.sqrt 2 * Real.Gamma k) * (t - (2 * k - 1)) := by
  have hk0 : 0 < k := by linarith
  obtain ⟨i1, e1⟩ := mom (s := -(1 / 2)) hk0 (by linarith)
  obtain ⟨i2, e2⟩ := mom (s := 1 / 2) hk0 (by linarith)
  have hae : uu t =ᵐ[gammaMeasure k 1]
      fun g => t / Real.sqrt 2 * g ^ (-(1 / 2) : ℝ) - Real.sqrt 2 * g ^ (1 / 2 : ℝ) := by
    filter_upwards [gamma_ae_pos] with g hg using uu_eq hg
  have hint : Integrable (fun g => t / Real.sqrt 2 * g ^ (-(1 / 2) : ℝ) -
      Real.sqrt 2 * g ^ (1 / 2 : ℝ)) (gammaMeasure k 1) :=
    (i1.const_mul _).sub (i2.const_mul _)
  refine ⟨hint.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_sub (i1.const_mul _) (i2.const_mul _),
    integral_const_mul, integral_const_mul, e1, e2]
  have hG : Real.Gamma (k + 1 / 2) = (k - 1 / 2) * Real.Gamma (k - 1 / 2) := by
    rw [show k + 1 / 2 = (k - 1 / 2) + 1 by ring, Real.Gamma_add_one (by linarith)]
  rw [hG, show k + -(1 / 2) = k - 1 / 2 by ring]
  have hGk := Real.Gamma_pos_of_pos hk0
  have h2 : 0 < Real.sqrt 2 := by positivity
  have h22 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp
  rw [h22]
  ring

lemma sq_int {k : ℝ} (hk : 0 < k) :
    Integrable (fun g => Real.sqrt (2 * g)) (gammaMeasure k 1) ∧
      0 < ∫ g, Real.sqrt (2 * g) ∂(gammaMeasure k 1) := by
  obtain ⟨i2, e2⟩ := mom (s := 1 / 2) hk (by linarith)
  have hae : (fun g => Real.sqrt (2 * g)) =ᵐ[gammaMeasure k 1]
      fun g => Real.sqrt 2 * g ^ (1 / 2 : ℝ) := by
    filter_upwards [gamma_ae_pos] with g hg using sqrt2g hg
  refine ⟨(i2.const_mul _).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_const_mul, e2]
  have := Real.Gamma_pos_of_pos (show 0 < k + 1 / 2 by linarith)
  have := Real.Gamma_pos_of_pos hk
  positivity

lemma lowcase {k t : ℝ} (hk : 0 < k) (hk2 : k ≤ 1 / 2) (ht : 0 < t) :
    ∃ w : ℝ → ℝ, Integrable w (gammaMeasure k 1) ∧ (∀ g, w g ≤ uu t g) ∧
      0 < ∫ g, w g ∂(gammaMeasure k 1) := by
  haveI := gamma_prob hk
  obtain ⟨isq, psq⟩ := sq_int hk
  set I := ∫ g, Real.sqrt (2 * g) ∂(gammaMeasure k 1)
  set h : ℝ → ℝ := fun g => t / Real.sqrt (2 * g) with hh
  have hmeas : Measurable h := by simp only [hh]; fun_prop
  have hnn : ∀ g, 0 ≤ h g := fun g => div_nonneg ht.le (Real.sqrt_nonneg _)
  have htop : ∫⁻ g, ENNReal.ofReal (h g) ∂(gammaMeasure k 1) = ⊤ := by
    have hae : (fun g => ENNReal.ofReal (h g)) =ᵐ[gammaMeasure k 1]
        fun g => ENNReal.ofReal (t / Real.sqrt 2) * ENNReal.ofReal (g ^ (-(1 / 2) : ℝ)) := by
      filter_upwards [gamma_ae_pos] with g hg
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [hh]
      rw [sqrt2g hg, Real.rpow_neg hg.le]
      field_simp
    rw [lintegral_congr_ae hae, lintegral_const_mul _ (by fun_prop), mom_inf hk (by linarith),
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
  set F : ℕ → ℝ → ENNReal := fun n g => ENNReal.ofReal (min (h g) n) with hF
  have hFm : ∀ n, Measurable (F n) := fun n => by simp only [hF]; fun_prop
  have hmono : Monotone F := by
    intro a b hab g
    simp only [hF]
    exact ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast hab))
  have hsup : ∀ g, ⨆ n, F n g = ENNReal.ofReal (h g) := by
    intro g
    apply le_antisymm
    · exact iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _)
    · obtain ⟨n, hn⟩ := exists_nat_ge (h g)
      exact le_iSup_of_le n (by simp only [hF]; rw [min_eq_left hn])
  have hlim := lintegral_iSup (μ := gammaMeasure k 1) hFm hmono
  simp_rw [hsup] at hlim
  rw [htop] at hlim
  have hlt : ENNReal.ofReal I < ⨆ n, ∫⁻ g, F n g ∂(gammaMeasure k 1) := by
    rw [← hlim]; exact ENNReal.ofReal_lt_top
  obtain ⟨n, hn⟩ := lt_iSup_iff.1 hlt
  refine ⟨fun g => min (h g) n - Real.sqrt (2 * g), ?_, ?_, ?_⟩
  · have hb : Integrable (fun g => min (h g) n) (gammaMeasure k 1) :=
      Integrable.of_bound (by fun_prop) n (Eventually.of_forall fun g => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hnn g) (Nat.cast_nonneg n))]
        exact min_le_right _ _)
    exact hb.sub isq
  · intro g
    rcases lt_or_ge 0 g with hg | hg
    · rw [uu_eq' hg]
      have := min_le_left (h g) n
      simp only [hh] at this ⊢
      linarith
    · rw [uu_nonpos_arg hg]
      simp only [hh]
      rw [Real.sqrt_eq_zero'.2 (by linarith), div_zero, sub_zero]
      exact min_le_left _ _
  · have hb : Integrable (fun g => min (h g) n) (gammaMeasure k 1) :=
      Integrable.of_bound (by fun_prop) n (Eventually.of_forall fun g => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hnn g) (Nat.cast_nonneg n))]
        exact min_le_right _ _)
    rw [integral_sub hb isq]
    have hfin : ∫⁻ g, F n g ∂(gammaMeasure k 1) ≠ ⊤ := by
      apply ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := n))
      calc ∫⁻ g, F n g ∂(gammaMeasure k 1) ≤ ∫⁻ _, ENNReal.ofReal n ∂(gammaMeasure k 1) :=
            lintegral_mono fun g => ENNReal.ofReal_le_ofReal (min_le_right _ _)
        _ = ENNReal.ofReal n := by simp
    have he : ∫ g, min (h g) n ∂(gammaMeasure k 1) = (∫⁻ g, F n g ∂(gammaMeasure k 1)).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun g =>
        le_min (hnn g) (Nat.cast_nonneg n)) hb.aestronglyMeasurable]
    rw [he]
    have := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hfin).2 hn
    rw [ENNReal.toReal_ofReal psq.le] at this
    linarith

lemma negcase {k t : ℝ} (hk : 0 < k) (ht : t ≤ 0) :
    ∃ w : ℝ → ℝ, Integrable w (gammaMeasure k 1) ∧ (∀ g, uu t g ≤ w g) ∧
      ∫ g, w g ∂(gammaMeasure k 1) < 0 := by
  obtain ⟨isq, psq⟩ := sq_int hk
  refine ⟨fun g => -Real.sqrt (2 * g), isq.neg, fun g => ?_, ?_⟩
  · rcases lt_or_ge 0 g with hg | hg
    · rw [uu_eq' hg]
      have : t / Real.sqrt (2 * g) ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht (Real.sqrt_nonneg _)
      linarith
    · simp only
      rw [uu_nonpos_arg hg, Real.sqrt_eq_zero'.2 (by linarith), neg_zero]
  · rw [integral_neg]; linarith

end CV

namespace CV

noncomputable def AA (θ σ : ℝ) : ℝ := Real.sqrt (θ ^ 2 + σ ^ 2) / θ

noncomputable def eps (θ σ : ℝ) : ℝ := (Real.sqrt (AA θ σ ^ 2 - 1))⁻¹

lemma AA_gt {θ σ : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) : 1 < AA θ σ := by
  have := ap_gt hθ hσ
  unfold ap at this; unfold AA; linarith

lemma eps_eq {θ σ : ℝ} (hθ : 0 < θ) (hσ : 0 < σ) : eps θ σ = θ / σ := by
  unfold eps AA
  have h1 : (Real.sqrt (θ ^ 2 + σ ^ 2) / θ) ^ 2 - 1 = (σ / θ) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  rw [h1, Real.sqrt_sq (by positivity), inv_div]

lemma eps_tendsto {θ : ℝ} (hθ : 0 < θ) : Tendsto (eps θ) atTop (𝓝[>] 0) := by
  have h : Tendsto (fun σ : ℝ => θ / σ) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with σ hσ
    exact div_pos hθ hσ
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with σ hσ
  exact (eps_eq hθ hσ).symm

lemma mm_eq (k θ σ : ℝ) :
    mm k (ap θ σ) = median (linearGamma k (1 + AA θ σ) (1 - AA θ σ)) := by
  unfold mm ap AA
  congr 2
  ring

lemma cdf_eps {k θ σ t : ℝ} (hk : 0 < k) (hθ : 0 < θ) (hσ : 0 < σ) :
    (linearGamma k (1 + AA θ σ) (1 - AA θ σ)).real (Iic t) =
      ∫ g, Phi (eps θ σ * uu t g) ∂(gammaMeasure k 1) := by
  rw [cdf_formula hk (AA_gt hθ hσ)]
  rfl

lemma int_Phi_mono {k ε : ℝ} (hk : 0 < k) (hε : 0 < ε) {u w : ℝ → ℝ}
    (hu : AEMeasurable u (gammaMeasure k 1)) (hw : AEMeasurable w (gammaMeasure k 1))
    (h : ∀ g, u g ≤ w g) :
    ∫ g, Phi (ε * u g) ∂(gammaMeasure k 1) ≤ ∫ g, Phi (ε * w g) ∂(gammaMeasure k 1) := by
  haveI := gamma_prob hk
  have hb : ∀ v : ℝ → ℝ, AEMeasurable v (gammaMeasure k 1) →
      Integrable (fun g => Phi (ε * v g)) (gammaMeasure k 1) :=
    fun v hv => Integrable.of_bound
      (Phi_mono.measurable.comp_aemeasurable (hv.const_mul ε)).aestronglyMeasurable 1
      (Eventually.of_forall fun g => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Phi_nonneg _)]; exact Phi_le_one _)
  exact integral_mono (hb u hu) (hb w hw) fun g =>
    Phi_mono (mul_le_mul_of_nonneg_left (h g) hε.le)

lemma upper {k θ t : ℝ} (hk : 0 < k) (hθ : 0 < θ) (w : ℝ → ℝ)
    (hw : Integrable w (gammaMeasure k 1)) (hle : ∀ g, w g ≤ uu t g)
    (hpos : 0 < ∫ g, w g ∂(gammaMeasure k 1)) :
    ∀ᶠ σ in atTop, 1 / 2 ≤ (linearGamma k (1 + AA θ σ) (1 - AA θ σ)).real (Iic t) := by
  haveI := gamma_prob hk
  have hl := (D_lim (gammaMeasure k 1) w hw).comp (eps_tendsto hθ)
  have hev := hl.eventually (eventually_gt_nhds (mul_pos phi0_pos hpos))
  filter_upwards [hev, eventually_gt_atTop 0] with σ h1 hσ
  simp only [Function.comp] at h1
  have he : 0 < eps θ σ := by rw [eps_eq hθ hσ]; exact div_pos hθ hσ
  rw [cdf_eps hk hθ hσ]
  have h2 : 1 / 2 < ∫ g, Phi (eps θ σ * w g) ∂(gammaMeasure k 1) := by
    have := (lt_div_iff₀ he).1 h1
    linarith
  exact h2.le.trans (int_Phi_mono hk he hw.aestronglyMeasurable.aemeasurable (meas_uu t).aemeasurable hle)

lemma lower {k θ t : ℝ} (hk : 0 < k) (hθ : 0 < θ) (w : ℝ → ℝ)
    (hw : Integrable w (gammaMeasure k 1)) (hle : ∀ g, uu t g ≤ w g)
    (hneg : ∫ g, w g ∂(gammaMeasure k 1) < 0) :
    ∀ᶠ σ in atTop, (linearGamma k (1 + AA θ σ) (1 - AA θ σ)).real (Iic t) < 1 / 2 := by
  haveI := gamma_prob hk
  have hl := (D_lim (gammaMeasure k 1) w hw).comp (eps_tendsto hθ)
  have hev := hl.eventually (eventually_lt_nhds (mul_neg_of_pos_of_neg phi0_pos hneg))
  filter_upwards [hev, eventually_gt_atTop 0] with σ h1 hσ
  simp only [Function.comp] at h1
  have he : 0 < eps θ σ := by rw [eps_eq hθ hσ]; exact div_pos hθ hσ
  rw [cdf_eps hk hθ hσ]
  have h2 : ∫ g, Phi (eps θ σ * w g) ∂(gammaMeasure k 1) < 1 / 2 := by
    have := (div_lt_iff₀ he).1 h1
    linarith
  exact lt_of_le_of_lt (int_Phi_mono hk he (meas_uu t).aemeasurable hw.aestronglyMeasurable.aemeasurable hle) h2

theorem mm_lim {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ) :
    Tendsto (fun σ => mm (r / 2) (ap θ σ)) atTop (𝓝 (if 1 < r then r - 1 else 0)) := by
  set k := r / 2 with hkdef
  have hk : 0 < k := by linarith
  haveI : ∀ σ, IsProbabilityMeasure (linearGamma k (1 + AA θ σ) (1 - AA θ σ)) :=
    fun σ => lg_prob hk _ _
  simp_rw [mm_eq]
  apply tendsto_median
  intro δ hδ
  split_ifs with h1
  · have hk2 : 1 / 2 < k := by linarith
    have hL : 2 * k - 1 = r - 1 := by rw [hkdef]; ring
    obtain ⟨iu1, eu1⟩ := Eu (t := r - 1 - δ) hk2
    obtain ⟨iu2, eu2⟩ := Eu (t := r - 1 + δ) hk2
    have hC : 0 < Real.Gamma (k - 1 / 2) / (Real.sqrt 2 * Real.Gamma k) := by
      have := Real.Gamma_pos_of_pos (show 0 < k - 1 / 2 by linarith)
      have := Real.Gamma_pos_of_pos hk
      positivity
    have l1 := lower hk hθ (uu (r - 1 - δ)) iu1 (fun g => le_rfl) (by
      rw [eu1, hL]; nlinarith)
    have l2 := upper hk hθ (uu (r - 1 + δ)) iu2 (fun g => le_rfl) (by
      rw [eu2, hL]; nlinarith)
    filter_upwards [l1, l2] with σ a b using ⟨a, b⟩
  · obtain ⟨w1, iw1, hw1, nw1⟩ := negcase hk (show 0 - δ ≤ 0 by linarith)
    have hk2 : k ≤ 1 / 2 := by rw [hkdef]; push_neg at h1; linarith
    obtain ⟨w2, iw2, hw2, pw2⟩ := lowcase hk hk2 (show 0 < 0 + δ by linarith)
    have l1 := lower hk hθ w1 iw1 hw1 nw1
    have l2 := upper hk hθ w2 iw2 hw2 pw2
    filter_upwards [l1, l2] with σ a b using ⟨a, b⟩

theorem part2 {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ) :
    Tendsto (vgMedian r θ) atTop (𝓝 (if 1 < r then (r - 1) * θ else 0)) := by
  have h := (mm_lim hr hθ).const_mul θ
  have he : vgMedian r θ = fun σ => θ * mm (r / 2) (ap θ σ) :=
    funext fun σ => vg_eq hr hθ
  rw [he]
  convert h using 2
  split_ifs <;> ring

theorem part3b {r θ σ : ℝ} (hr : 0 < r) (hθ : 0 < θ) (hσ : 0 < σ) :
    max 0 ((r - 1) * θ) < vgMedian r θ σ := by
  have hlim := part2 hr hθ
  have hanti := part1 hr hθ
  have hle : (if 1 < r then (r - 1) * θ else 0) ≤ vgMedian r θ (σ + 1) := by
    apply le_of_tendsto hlim
    filter_upwards [eventually_gt_atTop (σ + 1)] with x hx
    exact (hanti (show σ + 1 ∈ Ioi 0 by simp only [mem_Ioi]; linarith)
      (show x ∈ Ioi 0 by simp only [mem_Ioi]; linarith) hx).le
  have hlt := hanti (show σ ∈ Ioi 0 from hσ) (show σ + 1 ∈ Ioi 0 by simp only [mem_Ioi]; linarith)
    (by linarith)
  have hmax : max 0 ((r - 1) * θ) = if 1 < r then (r - 1) * θ else 0 := by
    split_ifs with h
    · exact max_eq_right (by nlinarith)
    · push_neg at h
      exact max_eq_left (by nlinarith)
  rw [hmax]
  linarith

end CV

/-- Piece C (Corollary 2.3 without the explicit gamma bounds). -/
theorem C_vg (r θ : ℝ) (hr : 0 < r) (hθ : 0 < θ) :
    StrictAntiOn (vgMedian r θ) (Ioi 0) ∧
    Tendsto (vgMedian r θ) atTop (𝓝 (if 1 < r then (r - 1) * θ else 0)) ∧
    ∀ σ : ℝ, 0 < σ →
      vgMedian r θ σ < median (gammaMeasure (r / 2) (2 * θ)⁻¹) ∧
      max 0 ((r - 1) * θ) < vgMedian r θ σ :=
  ⟨CV.part1 hr hθ, CV.part2 hr hθ, fun σ hσ => ⟨CV.part3a hr hθ hσ, CV.part3b hr hθ hσ⟩⟩



namespace GH

/-- `w^(η-1) exp(-(A w + B/w)/2)`, the integrand of `2 (B/A)^(η/2) K_η(√(AB))`. -/
noncomputable def fK (η A B w : ℝ) : ℝ := w ^ (η - 1) * Real.exp (-(A * w + B / w) / 2)

lemma fK_measurable (η A B : ℝ) : Measurable (fK η A B) := by
  unfold fK; fun_prop

lemma fK_pos {η A B w : ℝ} (hw : 0 < w) : 0 < fK η A B w :=
  mul_pos (Real.rpow_pos_of_pos hw _) (Real.exp_pos _)

lemma fK_integrableOn_Ioi_one (η : ℝ) {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    IntegrableOn (fK η A B) (Ioi 1) := by
  set m := max (η - 1) 0
  have hint : IntegrableOn (fun x : ℝ => x ^ m * Real.exp (-(A / 2) * x ^ (1 : ℝ))) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (lt_of_lt_of_le (by norm_num) (le_max_right _ _)) one_pos (by positivity)
  have hint1 := hint.mono_set (Ioi_subset_Ioi zero_le_one)
  refine hint1.mono' (fK_measurable η A B).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
  have hw0 : 0 < w := lt_trans one_pos hw
  rw [Real.norm_eq_abs, abs_of_pos (fK_pos hw0), fK, Real.rpow_one]
  apply mul_le_mul
  · exact Real.rpow_le_rpow_of_exponent_le (le_of_lt hw) (le_max_left _ _)
  · apply Real.exp_le_exp.2
    have : 0 ≤ B / w := div_nonneg hB hw0.le
    nlinarith
  · exact (Real.exp_pos _).le
  · exact (Real.rpow_pos_of_pos hw0 _).le

lemma fK_integrableOn_Ioc (η : ℝ) {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (h : 0 < B ∨ 0 < η) :
    IntegrableOn (fK η A B) (Ioc 0 1) := by
  rcases h with hB' | hη
  · -- bounded on (0, 1]
    obtain ⟨n, hn⟩ := exists_nat_ge (1 - η)
    set C : ℝ := (n.factorial : ℝ) * (2 / B) ^ n
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := by
      rw [isFiniteMeasure_restrict]; simp
    refine Integrable.of_bound (fK_measurable η A B).aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
    obtain ⟨hw0, hw1⟩ := hw
    rw [Real.norm_eq_abs, abs_of_pos (fK_pos hw0), fK]
    have hy : 0 ≤ B / (2 * w) := by positivity
    have hexp := Real.pow_div_factorial_le_exp (B / (2 * w)) hy n
    have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    have h1 : Real.exp (-(A * w + B / w) / 2) ≤ Real.exp (-(B / (2 * w))) := by
      apply Real.exp_le_exp.2
      have : B / w / 2 = B / (2 * w) := by field_simp
      nlinarith [mul_pos hA hw0]
    have h2 : Real.exp (-(B / (2 * w))) ≤ C * w ^ n := by
      have hpos : 0 < (B / (2 * w)) ^ n := by positivity
      have hle : Real.exp (-(B / (2 * w))) ≤ n.factorial / (B / (2 * w)) ^ n := by
        rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hpos, one_mul]
        rw [div_le_iff₀ hfac] at hexp
        linarith
      have e : (n.factorial : ℝ) / (B / (2 * w)) ^ n = C * w ^ n := by
        simp only [C]
        rw [div_pow, div_pow, mul_pow]
        field_simp
      linarith
    have h3 : w ^ (η - 1) * w ^ n ≤ 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hw0]
      exact Real.rpow_le_one hw0.le hw1 (by linarith)
    calc w ^ (η - 1) * Real.exp (-(A * w + B / w) / 2)
        ≤ w ^ (η - 1) * (C * w ^ n) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (Real.rpow_pos_of_pos hw0 _).le
      _ = C * (w ^ (η - 1) * w ^ n) := by ring
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = C := mul_one C
  · have hi : IntegrableOn (fun w : ℝ => w ^ (η - 1)) (Ioc 0 1) := by
      have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := η - 1) (by linarith)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 this
    refine hi.mono' (fK_measurable η A B).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
    rw [Real.norm_eq_abs, abs_of_pos (fK_pos hw.1), fK]
    have : Real.exp (-(A * w + B / w) / 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ B / w := div_nonneg hB hw.1.le
      nlinarith [mul_pos hA hw.1]
    calc w ^ (η - 1) * Real.exp (-(A * w + B / w) / 2) ≤ w ^ (η - 1) * 1 :=
          mul_le_mul_of_nonneg_left this (Real.rpow_pos_of_pos hw.1 _).le
      _ = w ^ (η - 1) := mul_one _

lemma fK_integrableOn (η : ℝ) {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (h : 0 < B ∨ 0 < η) :
    IntegrableOn (fK η A B) (Ioi 0) := by
  have : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [this]
  exact (fK_integrableOn_Ioc η hA hB h).union (fK_integrableOn_Ioi_one η hA hB)

/-- `I η A B = ∫_0^∞ w^(η-1) exp(-(A w + B/w)/2) dw`. -/
noncomputable def IK (η A B : ℝ) : ℝ := ∫ w in Ioi 0, fK η A B w

lemma IK_pos (η : ℝ) {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (h : 0 < B ∨ 0 < η) : 0 < IK η A B := by
  unfold IK
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have : Ioi (0 : ℝ) ⊆ Function.support (fK η A B) ∩ Ioi 0 :=
      fun w hw => ⟨(fK_pos hw).ne', hw⟩
    refine lt_of_lt_of_le ?_ (measure_mono this)
    simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    exact (fK_pos hw).le
  · exact fK_integrableOn η hA hB h

/-- The function whose derivative gives the recurrence. -/
noncomputable def gK (ν A B w : ℝ) : ℝ :=
  if 0 < w then w ^ ν * Real.exp (-(A * w + B / w) / 2) else 0

lemma gK_hasDerivAt (ν A B : ℝ) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (gK ν A B)
      (ν * fK ν A B w - A / 2 * fK (ν + 1) A B w + B / 2 * fK (ν - 1) A B w) w := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ ν) (ν * w ^ (ν - 1)) w :=
    Real.hasDerivAt_rpow_const (Or.inl hw.ne')
  have hin : HasDerivAt (fun x : ℝ => -(A * x + B / x) / 2) (-(A - B / w ^ 2) / 2) w := by
    have ha := (hasDerivAt_id w).const_mul A
    have hb := (hasDerivAt_inv hw.ne').const_mul B
    have h2 := ((ha.add hb).neg).div_const 2
    refine (h2.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    simp [div_eq_mul_inv]
  have h3 := h1.mul hin.exp
  have heq : gK ν A B =ᶠ[𝓝 w] fun x => x ^ ν * Real.exp (-(A * x + B / x) / 2) := by
    filter_upwards [lt_mem_nhds hw] with x hx
    simp [gK, hx]
  refine (h3.congr_of_eventuallyEq heq).congr_deriv ?_
  have hw2 : w ^ (ν + 1 - 1) = w ^ ν := by norm_num
  have hw3 : w ^ (ν - 1 - 1) = w ^ ν / w ^ 2 := by
    rw [show ν - 1 - 1 = ν - 2 by ring, Real.rpow_sub hw]; norm_cast
  simp only [fK, hw2, hw3]
  field_simp
  ring

lemma gK_tendsto_zero (ν : ℝ) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    Tendsto (gK ν A B) (𝓝[>] 0) (𝓝 0) := by
  have hinv : Tendsto (fun w : ℝ => w⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-ν) (B / 2) (by positivity)).comp hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with w hw
    simp only [gK, if_pos (show 0 < w from hw)]
    exact (mul_pos (Real.rpow_pos_of_pos hw _) (Real.exp_pos _)).le
  · filter_upwards [self_mem_nhdsWithin] with w hw
    have hw : 0 < w := hw
    simp only [gK, if_pos hw, Function.comp]
    rw [Real.inv_rpow hw.le, Real.rpow_neg hw.le, inv_inv]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_pos_of_pos hw _).le
    apply Real.exp_le_exp.2
    have : 0 < A * w := mul_pos hA hw
    rw [div_eq_mul_inv B w]
    nlinarith

lemma gK_continuousWithinAt (ν : ℝ) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ContinuousWithinAt (gK ν A B) (Ici 0) 0 := by
  have h0 : gK ν A B 0 = 0 := by simp [gK]
  rw [ContinuousWithinAt, h0]
  have hI : Ici (0 : ℝ) = Ioi 0 ∪ {0} := by
    ext x; simp [le_iff_lt_or_eq, eq_comm, or_comm]
  rw [hI, nhdsWithin_union, tendsto_sup]
  refine ⟨gK_tendsto_zero ν hA hB, ?_⟩
  rw [nhdsWithin_singleton, tendsto_pure_left]
  intro s hs
  simpa [h0] using mem_of_mem_nhds hs

lemma gK_tendsto_atTop (ν : ℝ) {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    Tendsto (gK ν A B) atTop (𝓝 0) := by
  have hlim := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ν (A / 2) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with w hw
    simp only [gK, if_pos hw]
    exact (mul_pos (Real.rpow_pos_of_pos hw _) (Real.exp_pos _)).le
  · filter_upwards [eventually_gt_atTop 0] with w hw
    simp only [gK, if_pos hw]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_pos_of_pos hw _).le
    apply Real.exp_le_exp.2
    have : 0 ≤ B / w := div_nonneg hB hw.le
    nlinarith

/-- The recurrence `A I(ν+1) = 2ν I(ν) + B I(ν-1)` (integration by parts). -/
lemma IK_recurrence (ν : ℝ) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    A * IK (ν + 1) A B = 2 * ν * IK ν A B + B * IK (ν - 1) A B := by
  have i0 := fK_integrableOn ν hA hB.le (Or.inl hB)
  have i1 := fK_integrableOn (ν + 1) hA hB.le (Or.inl hB)
  have i2 := fK_integrableOn (ν - 1) hA hB.le (Or.inl hB)
  have hint : IntegrableOn
      (fun w => ν * fK ν A B w - A / 2 * fK (ν + 1) A B w + B / 2 * fK (ν - 1) A B w) (Ioi 0) :=
    ((i0.const_mul ν).sub (i1.const_mul (A / 2))).add (i2.const_mul (B / 2))
  have key := integral_Ioi_of_hasDerivAt_of_tendsto (gK_continuousWithinAt ν hA hB)
    (fun w hw => gK_hasDerivAt ν A B hw) hint (gK_tendsto_atTop ν hA hB.le)
  have h0 : gK ν A B 0 = 0 := by simp [gK]
  rw [h0, sub_zero] at key
  have e : (∫ x in Ioi 0, ν * fK ν A B x - A / 2 * fK (ν + 1) A B x + B / 2 * fK (ν - 1) A B x) =
      ν * IK ν A B - A / 2 * IK (ν + 1) A B + B / 2 * IK (ν - 1) A B := by
    rw [integral_add ?_ ?_, integral_sub ?_ ?_, integral_const_mul, integral_const_mul,
      integral_const_mul]
    · rfl
    · exact i0.const_mul ν
    · exact i1.const_mul _
    · exact (i0.const_mul ν).sub (i1.const_mul _)
    · exact i2.const_mul _
  rw [e] at key
  linarith

lemma fK_add_one (η A B : ℝ) {w : ℝ} (hw : 0 < w) : fK (η + 1) A B w = w * fK η A B w := by
  unfold fK
  rw [show η + 1 - 1 = (η - 1) + 1 by ring, Real.rpow_add_one hw.ne']
  ring

/-- Strict Cauchy-Schwarz: `I(ν)² < I(ν-1) I(ν+1)`. -/
lemma IK_sq_lt (ν : ℝ) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    IK ν A B ^ 2 < IK (ν - 1) A B * IK (ν + 1) A B := by
  have i0 := fK_integrableOn ν hA hB.le (Or.inl hB)
  have i1 := fK_integrableOn (ν + 1) hA hB.le (Or.inl hB)
  have i2 := fK_integrableOn (ν - 1) hA hB.le (Or.inl hB)
  have hP := IK_pos (ν - 1) hA hB.le (Or.inl hB)
  set P := IK (ν - 1) A B
  set Q := IK ν A B
  set S := IK (ν + 1) A B
  set t := Q / P
  have hcomb : IntegrableOn
      (fun w => fK (ν + 1) A B w - 2 * t * fK ν A B w + t ^ 2 * fK (ν - 1) A B w) (Ioi 0) :=
    (i1.sub (i0.const_mul _)).add (i2.const_mul _)
  have hpt : ∀ w ∈ Ioi (0 : ℝ),
      fK (ν + 1) A B w - 2 * t * fK ν A B w + t ^ 2 * fK (ν - 1) A B w =
        fK (ν - 1) A B w * (w - t) ^ 2 := by
    intro w hw
    have h1 : fK ν A B w = w * fK (ν - 1) A B w := by
      have := fK_add_one (ν - 1) A B hw; rwa [sub_add_cancel] at this
    have h2 : fK (ν + 1) A B w = w * fK ν A B w := fK_add_one ν A B hw
    rw [h2, h1]; ring
  have hpos : 0 < ∫ w in Ioi 0,
      (fK (ν + 1) A B w - 2 * t * fK ν A B w + t ^ 2 * fK (ν - 1) A B w) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hpt]
    have hint : IntegrableOn (fun w => fK (ν - 1) A B w * (w - t) ^ 2) (Ioi 0) :=
      hcomb.congr_fun hpt measurableSet_Ioi
    rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint]
    · have hsub : Ioi (0 : ℝ) \ {t} ⊆
          Function.support (fun w => fK (ν - 1) A B w * (w - t) ^ 2) ∩ Ioi 0 := by
        intro w hw
        refine ⟨?_, hw.1⟩
        have hwt : w - t ≠ 0 := sub_ne_zero.2 hw.2
        exact (mul_pos (fK_pos hw.1) (by positivity : 0 < (w - t) ^ 2)).ne'
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      rw [measure_sdiff_null (measure_singleton t)]
      simp
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      exact mul_nonneg (fK_pos hw).le (sq_nonneg _)
  rw [integral_add ?_ ?_, integral_sub ?_ ?_, integral_const_mul, integral_const_mul] at hpos
  · change 0 < S - 2 * t * Q + t ^ 2 * P at hpos
    have : S - 2 * t * Q + t ^ 2 * P = S - Q ^ 2 / P := by
      simp only [t]; field_simp; ring
    rw [this] at hpos
    have h3 : Q ^ 2 / P < S := by linarith
    rw [div_lt_iff₀ hP] at h3
    linarith
  · exact i1
  · exact i0.const_mul _
  · exact i1.sub (i0.const_mul _)
  · exact i2.const_mul _

/-- The Bessel ratio bound in integral form: `(ν + √(ν² + AB)) I(ν) < A I(ν+1)`. -/
lemma IK_ratio (ν : ℝ) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    (ν + Real.sqrt (ν ^ 2 + A * B)) * IK ν A B < A * IK (ν + 1) A B := by
  have hrec := IK_recurrence ν hA hB
  have hcs := IK_sq_lt ν hA hB
  have hP := IK_pos (ν - 1) hA hB.le (Or.inl hB)
  have hQ := IK_pos ν hA hB.le (Or.inl hB)
  have hS := IK_pos (ν + 1) hA hB.le (Or.inl hB)
  set P := IK (ν - 1) A B
  set Q := IK ν A B
  set S := IK (ν + 1) A B
  have hX : 0 < A * S - ν * Q := by nlinarith [mul_pos hA hS, mul_pos hB hP]
  have hsq : (ν ^ 2 + A * B) * Q ^ 2 < (A * S - ν * Q) ^ 2 := by
    have : (A * S - ν * Q) ^ 2 - (ν ^ 2 + A * B) * Q ^ 2 = A * B * (P * S - Q ^ 2) := by
      have h2 : 2 * ν * Q = A * S - B * P := by linarith
      linear_combination (-(A * S)) * h2
    nlinarith [mul_pos (mul_pos hA hB) (sub_pos.2 hcs)]
  have hroot : Real.sqrt (ν ^ 2 + A * B) * Q < A * S - ν * Q := by
    have h1 : Real.sqrt (ν ^ 2 + A * B) * Q = Real.sqrt ((ν ^ 2 + A * B) * Q ^ 2) := by
      rw [Real.sqrt_mul' _ (sq_nonneg Q), Real.sqrt_sq hQ.le]
    rw [h1, Real.sqrt_lt' hX]
    exact hsq
  linarith



/-- The standard normal cdf. -/
noncomputable def Phi (x : ℝ) : ℝ := (gaussianReal 0 1).real (Iic x)

lemma phi_integrable : Integrable (gaussianPDFReal 0 1) :=
  integrable_gaussianPDFReal 0 1

lemma Phi_eq (x : ℝ) : Phi x = ∫ s in Iic x, gaussianPDFReal 0 1 s := by
  rw [Phi, Measure.real, gaussianReal_apply 0 one_ne_zero,
    integral_eq_lintegral_of_nonneg_ae]
  · rfl
  · exact Eventually.of_forall fun s => gaussianPDFReal_nonneg 0 1 s
  · exact (measurable_gaussianPDFReal 0 1).aestronglyMeasurable

lemma Phi_sub (x : ℝ) : Phi x - Phi 0 = ∫ s in (0)..x, gaussianPDFReal 0 1 s := by
  rw [Phi_eq, Phi_eq]
  exact intervalIntegral.integral_Iic_sub_Iic phi_integrable.integrableOn
    phi_integrable.integrableOn

lemma Phi_zero : Phi 0 = 1 / 2 := by
  have h1 : (∫ s in Iic (0 : ℝ), gaussianPDFReal 0 1 s) + ∫ s in Ioi 0, gaussianPDFReal 0 1 s = 1 := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      phi_integrable.integrableOn phi_integrable.integrableOn, Iic_union_Ioi, Measure.restrict_univ]
    exact integral_gaussianPDFReal_eq_one 0 one_ne_zero
  have h2 : (∫ s in Iic (0 : ℝ), gaussianPDFReal 0 1 s) = ∫ s in Ioi 0, gaussianPDFReal 0 1 s := by
    have := integral_comp_neg_Iic (0 : ℝ) (gaussianPDFReal 0 1)
    rw [neg_zero] at this
    rw [← this]
    congr 1
    funext s
    simp [gaussianPDFReal_def]
  rw [Phi_eq]
  linarith

lemma Phi_mono : Monotone Phi := fun _ _ h => measureReal_mono (Iic_subset_Iic.2 h)

lemma Phi_measurable : Measurable Phi := Phi_mono.measurable

lemma Phi_nonneg (x : ℝ) : 0 ≤ Phi x := measureReal_nonneg

lemma Phi_le_one (x : ℝ) : Phi x ≤ 1 := by
  unfold Phi; exact measureReal_le_one

lemma gaussianPDFReal_le_one (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
  rw [gaussianPDFReal_def]
  have h1 : Real.exp (-(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]; simp only [sub_zero, NNReal.coe_one, mul_one]
    have := sq_nonneg x
    linarith [div_nonneg this (show (0:ℝ) ≤ 2 by norm_num), neg_div 2 (x ^ 2)]
  have h2 : (Real.sqrt (2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    rw [Real.one_le_sqrt]; simp; nlinarith [Real.pi_gt_three]
  calc _ ≤ 1 * 1 := mul_le_mul h2 h1 (Real.exp_pos _).le zero_le_one
    _ = 1 := by ring

/-- `Φ(b z) - Φ(0) = ∫_0^b z φ(z s) ds`. -/
lemma Phi_sub_scaled (z b : ℝ) :
    Phi (b * z) - Phi 0 = ∫ s in (0)..b, z * gaussianPDFReal 0 1 (z * s) := by
  rw [Phi_sub, intervalIntegral.integral_const_mul]
  rcases eq_or_ne z 0 with hz | hz
  · simp [hz]
  · rw [intervalIntegral.integral_comp_mul_left (gaussianPDFReal 0 1) hz, smul_eq_mul, mul_zero,
      ← mul_assoc, mul_inv_cancel₀ hz, one_mul, mul_comm z b]


/-- The pointwise identity behind the Fubini step. -/
lemma inner_eq (lam A0 B0 ξ s : ℝ) {w : ℝ} (hw : 0 < w) :
    (ξ - w) / Real.sqrt w * gaussianPDFReal 0 1 ((ξ - w) / Real.sqrt w * s) * fK lam A0 B0 w =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (s ^ 2 * ξ) *
        (ξ * fK (lam - 1 / 2) (A0 + s ^ 2) (B0 + s ^ 2 * ξ ^ 2) w -
          fK (lam - 1 / 2 + 1) (A0 + s ^ 2) (B0 + s ^ 2 * ξ ^ 2) w) := by
  rw [fK_add_one _ _ _ hw]
  have hsw : 0 < Real.sqrt w := Real.sqrt_pos.2 hw
  have hs : Real.sqrt w ^ 2 = w := Real.sq_sqrt hw.le
  have hr : w ^ (lam - 1) = w ^ (lam - 1 / 2 - 1) * Real.sqrt w := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hw]; ring_nf
  have hexp : Real.exp (-((ξ - w) / Real.sqrt w * s - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) *
      Real.exp (-(A0 * w + B0 / w) / 2) = Real.exp (s ^ 2 * ξ) *
        Real.exp (-((A0 + s ^ 2) * w + (B0 + s ^ 2 * ξ ^ 2) / w) / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    simp only [NNReal.coe_one, mul_one]
    rw [sub_zero, mul_pow, div_pow, hs]
    field_simp
    ring
  unfold fK
  rw [hr, gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one] at hexp ⊢
  set E1 := Real.exp (-((ξ - w) / Real.sqrt w * s - 0) ^ 2 / 2)
  set E2 := Real.exp (-(A0 * w + B0 / w) / 2)
  set E3 := Real.exp (s ^ 2 * ξ)
  set E4 := Real.exp (-((A0 + s ^ 2) * w + (B0 + s ^ 2 * ξ ^ 2) / w) / 2)
  set c := (Real.sqrt (2 * Real.pi))⁻¹
  set P := w ^ (lam - 1 / 2 - 1)
  have : (ξ - w) / Real.sqrt w * (c * E1) * (P * Real.sqrt w * E2) = c * (ξ - w) * P * (E1 * E2) := by
    field_simp
  rw [this, hexp]
  ring

/-- The key sign: `ξ I_ν(A,B) < I_{ν+1}(A,B)` for `A = A0 + s²`, `B = B0 + s² ξ²`, `s > 0`. -/
lemma J_neg (lam A0 B0 : ℝ) (hA0 : 0 < A0) (hB0 : 0 ≤ B0) (h : 0 < B0 ∨ 1 / 2 < lam)
    {s : ℝ} (hs : 0 < s) :
    let ξ := (lam - 1 / 2 + Real.sqrt ((lam - 1 / 2) ^ 2 + B0 * A0)) / A0
    ξ * IK (lam - 1 / 2) (A0 + s ^ 2) (B0 + s ^ 2 * ξ ^ 2) -
      IK (lam - 1 / 2 + 1) (A0 + s ^ 2) (B0 + s ^ 2 * ξ ^ 2) < 0 := by
  intro ξ
  set ν := lam - 1 / 2 with hν
  set r := Real.sqrt (ν ^ 2 + B0 * A0) with hr
  have hr0 : 0 ≤ ν ^ 2 + B0 * A0 := by positivity
  have hr2 : r ^ 2 = ν ^ 2 + B0 * A0 := Real.sq_sqrt hr0
  have hrν : |ν| ≤ r := by
    rw [hr, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hξdef : ξ * A0 = ν + r := by
    show (ν + r) / A0 * A0 = ν + r; field_simp
  have hξ0 : 0 ≤ ξ := by
    have : 0 ≤ ν + r := by linarith [neg_abs_le ν]
    have : 0 ≤ ξ * A0 := by rw [hξdef]; exact this
    exact nonneg_of_mul_nonneg_left this hA0
  have hquad : A0 * ξ ^ 2 - 2 * ν * ξ - B0 = 0 := by
    have : A0 * (A0 * ξ ^ 2 - 2 * ν * ξ - B0) = 0 := by
      have e : A0 * (A0 * ξ ^ 2 - 2 * ν * ξ - B0) = (ξ * A0) ^ 2 - 2 * ν * (ξ * A0) - B0 * A0 := by ring
      rw [e, hξdef]; nlinarith [hr2]
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 hA0.ne'
    · exact h1
  set A := A0 + s ^ 2 with hA
  set B := B0 + s ^ 2 * ξ ^ 2 with hB
  have hApos : 0 < A := by positivity
  have hBpos : 0 < B := by
    rcases h with h | h
    · have := sq_nonneg (s * ξ); nlinarith
    · have hνp : 0 < ν := by rw [hν]; linarith
      have : 0 < ν + r := by linarith [le_abs_self ν]
      have hξp : 0 < ξ := by
        have : 0 < ξ * A0 := by rw [hξdef]; exact this
        exact pos_of_mul_pos_left this hA0.le
      positivity
  have hkey : Real.sqrt (ν ^ 2 + A * B) = ξ * A - ν := by
    have h0 : 0 ≤ ξ * A - ν := by
      have : ξ * A - ν = r + ξ * s ^ 2 := by rw [hA]; linarith [hξdef]
      rw [this]; positivity
    rw [← Real.sqrt_sq h0]
    congr 1
    have : (ξ * A - ν) ^ 2 - (ν ^ 2 + A * B) = A * (A0 * ξ ^ 2 - 2 * ν * ξ - B0) := by
      rw [hA, hB]; ring
    rw [hquad, mul_zero] at this
    linarith
  have hrat := IK_ratio ν hApos hBpos
  rw [hkey] at hrat
  have : A * (ξ * IK ν A B - IK (ν + 1) A B) < 0 := by nlinarith
  exact neg_of_mul_neg_right this hApos.le

/-- Inner integral in `w` is negative for `s > 0`. -/
lemma inner_neg (lam A0 B0 : ℝ) (hA0 : 0 < A0) (hB0 : 0 ≤ B0) (h : 0 < B0 ∨ 1 / 2 < lam)
    {s : ℝ} (hs : 0 < s) :
    let ξ := (lam - 1 / 2 + Real.sqrt ((lam - 1 / 2) ^ 2 + B0 * A0)) / A0
    ∫ w in Ioi 0, (ξ - w) / Real.sqrt w * gaussianPDFReal 0 1 ((ξ - w) / Real.sqrt w * s) *
      fK lam A0 B0 w < 0 := by
  intro ξ
  have hJ := J_neg lam A0 B0 hA0 hB0 h hs
  simp only at hJ
  set A := A0 + s ^ 2
  set B := B0 + s ^ 2 * ξ ^ 2
  have hApos : 0 < A := by positivity
  have hBpos : 0 < B := by
    by_contra hle
    push Not at hle
    have hB' : B = 0 := le_antisymm hle (by positivity)
    have i1 : IK (lam - 1 / 2) A B = ∫ w in Ioi 0, fK (lam - 1 / 2) A 0 w := by rw [hB']; rfl
    rcases h with h | h
    · have : B0 ≤ B := by simp only [B]; nlinarith [sq_nonneg (s * ξ)]
      linarith
    · -- `J_neg` itself shows `B > 0` in this case; recompute quickly
      have hν : 0 < lam - 1 / 2 := by linarith
      have hr : |lam - 1 / 2| ≤ Real.sqrt ((lam - 1 / 2) ^ 2 + B0 * A0) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
      have hξ : 0 < ξ := by
        apply div_pos _ hA0; linarith [le_abs_self (lam - 1 / 2)]
      have : 0 < B := by simp only [B]; positivity
      linarith
  have i0 := fK_integrableOn (lam - 1 / 2) hApos hBpos.le (Or.inl hBpos)
  have i1 := fK_integrableOn (lam - 1 / 2 + 1) hApos hBpos.le (Or.inl hBpos)
  rw [setIntegral_congr_fun measurableSet_Ioi (fun w hw => inner_eq lam A0 B0 ξ s hw)]
  rw [integral_const_mul, integral_sub (i0.const_mul ξ) i1, integral_const_mul]
  have hc : 0 < (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (s ^ 2 * ξ) := by positivity
  exact mul_neg_of_pos_of_neg hc hJ

/-- The core inequality: `∫ (Φ(β (ξ - w)/√w) - 1/2) f(w) dw < 0`. -/
lemma core (lam A0 B0 β : ℝ) (hA0 : 0 < A0) (hB0 : 0 ≤ B0) (h : 0 < B0 ∨ 1 / 2 < lam)
    (hβ : 0 < β) :
    let ξ := (lam - 1 / 2 + Real.sqrt ((lam - 1 / 2) ^ 2 + B0 * A0)) / A0
    ∫ w in Ioi 0, (Phi (β * ((ξ - w) / Real.sqrt w)) - 1 / 2) * fK lam A0 B0 w < 0 := by
  intro ξ
  set F : ℝ → ℝ → ℝ := fun w s =>
    (ξ - w) / Real.sqrt w * gaussianPDFReal 0 1 ((ξ - w) / Real.sqrt w * s) * fK lam A0 B0 w
    with hF
  have hz : Measurable fun p : ℝ × ℝ => (ξ - p.1) / Real.sqrt p.1 := by fun_prop
  have hFm : Measurable (Function.uncurry F) := by
    have := ((hz.mul ((measurable_gaussianPDFReal 0 1).comp (hz.mul measurable_snd))).mul
      ((fK_measurable lam A0 B0).comp measurable_fst))
    exact this
  have hν' : 0 < B0 ∨ 0 < lam - 1 / 2 := by
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hν1 : 0 < B0 ∨ 0 < lam - 1 / 2 + 1 := by
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  set G : ℝ → ℝ := fun w => |ξ * fK (lam - 1 / 2) A0 B0 w| + |fK (lam - 1 / 2 + 1) A0 B0 w|
  have hG : IntegrableOn G (Ioi 0) :=
    ((fK_integrableOn _ hA0 hB0 hν').const_mul ξ).abs.add (fK_integrableOn _ hA0 hB0 hν1).abs
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc 0 β))) := by
    have hGp : Integrable (fun p : ℝ × ℝ => G p.1 * (1 : ℝ))
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc 0 β))) :=
      hG.mul_prod (integrable_const 1)
    refine hGp.mono' hFm.aestronglyMeasurable (Eventually.of_forall ?_)
    rintro ⟨w, s⟩
    simp only [Function.uncurry, mul_one, hF]
    rcases le_or_gt w 0 with hw | hw
    · have : Real.sqrt w = 0 := Real.sqrt_eq_zero'.2 hw
      rw [this, div_zero, zero_mul, zero_mul, norm_zero]
      positivity
    · have hsw : 0 < Real.sqrt w := Real.sqrt_pos.2 hw
      have hφ0 := gaussianPDFReal_nonneg 0 1 ((ξ - w) / Real.sqrt w * s)
      have hφ1 := gaussianPDFReal_le_one ((ξ - w) / Real.sqrt w * s)
      have hf := fK_pos (η := lam) (A := A0) (B := B0) hw
      have hfν : fK lam A0 B0 w = Real.sqrt w * fK (lam - 1 / 2) A0 B0 w := by
        unfold fK
        rw [Real.sqrt_eq_rpow, ← mul_assoc, ← Real.rpow_add hw]; ring_nf
      have h1 : fK (lam - 1 / 2 + 1) A0 B0 w = w * fK (lam - 1 / 2) A0 B0 w := fK_add_one _ _ _ hw
      have hfν0 := fK_pos (η := lam - 1 / 2) (A := A0) (B := B0) hw
      simp only [G]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hφ0, abs_of_pos hf, h1,
        abs_mul ξ, abs_mul w, abs_of_pos hfν0, abs_of_pos hw, hfν]
      have e : |(ξ - w) / Real.sqrt w| * (Real.sqrt w * fK (lam - 1 / 2) A0 B0 w) =
          |ξ - w| * fK (lam - 1 / 2) A0 B0 w := by
        rw [abs_div, abs_of_pos hsw]; field_simp
      calc |(ξ - w) / Real.sqrt w| * gaussianPDFReal 0 1 ((ξ - w) / Real.sqrt w * s) *
            (Real.sqrt w * fK (lam - 1 / 2) A0 B0 w)
          ≤ |(ξ - w) / Real.sqrt w| * 1 * (Real.sqrt w * fK (lam - 1 / 2) A0 B0 w) := by gcongr
        _ = |ξ - w| * fK (lam - 1 / 2) A0 B0 w := by rw [mul_one, e]
        _ ≤ (|ξ| + w) * fK (lam - 1 / 2) A0 B0 w := by
          gcongr; calc |ξ - w| ≤ |ξ| + |w| := abs_sub _ _
            _ = |ξ| + w := by rw [abs_of_pos hw]
        _ = _ := by ring
  -- rewrite the integrand as an inner integral over `s`
  have hrw : ∀ w, (Phi (β * ((ξ - w) / Real.sqrt w)) - 1 / 2) * fK lam A0 B0 w =
      ∫ s in Ioc 0 β, F w s := by
    intro w
    rw [← Phi_zero, Phi_sub_scaled, intervalIntegral.integral_of_le hβ.le, ← integral_mul_const]
  simp_rw [hrw]
  rw [integral_integral_swap hint]
  have hK : IntegrableOn (fun s => ∫ w in Ioi 0, F w s) (Ioc 0 β) := hint.integral_prod_right
  rw [← intervalIntegral.integral_of_le hβ.le]
  have hneg : 0 < ∫ s in (0)..β, -(∫ w in Ioi 0, F w s) := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on _ _ hβ
    · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hβ.le).2 hK).neg
    · intro s hs
      have := inner_neg lam A0 B0 hA0 hB0 h hs.1
      simp only at this
      exact neg_pos.2 this
  rw [intervalIntegral.integral_neg] at hneg
  linarith

/-! ## The measure side. -/

lemma gigRaw_eq (lam δ γ : ℝ) : gigRaw lam δ γ =
    (volume.restrict (Ioi 0)).withDensity (fun w => ENNReal.ofReal (fK lam (γ ^ 2) (δ ^ 2) w)) := by
  unfold gigRaw fK
  congr 1
  funext w
  congr 3
  ring

lemma gigRaw_univ (lam δ γ : ℝ) (hγ : 0 < γ ^ 2) (h : 0 < δ ^ 2 ∨ 0 < lam) :
    gigRaw lam δ γ univ = ENNReal.ofReal (IK lam (γ ^ 2) (δ ^ 2)) := by
  rw [gigRaw_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, IK,
    ofReal_integral_eq_lintegral_ofReal (fK_integrableOn lam hγ (sq_nonneg δ) h)]
  exact (ae_restrict_mem measurableSet_Ioi).mono fun w hw => (fK_pos hw).le

lemma gig_prob (lam δ γ : ℝ) (hγ : 0 < γ ^ 2) (h : 0 < δ ^ 2 ∨ 0 < lam) :
    IsProbabilityMeasure (gigMeasure lam δ γ) := by
  constructor
  rw [gigMeasure, Measure.smul_apply, gigRaw_univ lam δ γ hγ h, smul_eq_mul]
  exact ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.2 (IK_pos lam hγ (sq_nonneg δ) h)).ne' ENNReal.ofReal_ne_top

lemma gig_integral (lam δ γ : ℝ) (hγ : 0 < γ ^ 2) (h : 0 < δ ^ 2 ∨ 0 < lam) (g : ℝ → ℝ) :
    ∫ w, g w ∂gigMeasure lam δ γ =
      (IK lam (γ ^ 2) (δ ^ 2))⁻¹ * ∫ w in Ioi 0, fK lam (γ ^ 2) (δ ^ 2) w * g w := by
  rw [gigMeasure, integral_smul_measure, gigRaw_univ lam δ γ hγ h, gigRaw_eq,
    integral_withDensity_eq_integral_toReal_smul (fK_measurable _ _ _).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (IK_pos lam hγ (sq_nonneg δ) h).le, smul_eq_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (fK_pos hw).le]

lemma gh_map_measurable (β : ℝ) : Measurable fun p : ℝ × ℝ => β * p.1 + Real.sqrt p.1 * p.2 := by
  fun_prop

lemma gh_cdf (lam α β δ t : ℝ) :
    (ghMeasure lam α β δ).real (Iic t) =
      ∫ w, (gaussianReal 0 1).real
        (Prod.mk w ⁻¹' ((fun p : ℝ × ℝ => β * p.1 + Real.sqrt p.1 * p.2) ⁻¹' Iic t))
        ∂gigMeasure lam δ (Real.sqrt (α ^ 2 - β ^ 2)) := by
  have hS : MeasurableSet ((fun p : ℝ × ℝ => β * p.1 + Real.sqrt p.1 * p.2) ⁻¹' Iic t) :=
    gh_map_measurable β measurableSet_Iic
  rw [ghMeasure, map_measureReal_apply (gh_map_measurable β) measurableSet_Iic, measureReal_def,
    Measure.prod_apply hS, ← integral_toReal (measurable_measure_prodMk_left hS).aemeasurable
      (Eventually.of_forall fun _ => measure_lt_top _ _)]
  rfl

lemma slice_eq (β t : ℝ) {w : ℝ} (hw : 0 < w) :
    Prod.mk w ⁻¹' ((fun p : ℝ × ℝ => β * p.1 + Real.sqrt p.1 * p.2) ⁻¹' Iic t) =
      Iic ((t - β * w) / Real.sqrt w) := by
  have hsw : 0 < Real.sqrt w := Real.sqrt_pos.2 hw
  ext z
  simp only [mem_preimage, mem_Iic]
  rw [le_div_iff₀ hsw]
  constructor <;> intro h <;> linarith

theorem gh_median_lower (lam α β δ : ℝ) (hβ : 0 < β) (hβα : β < α) (hδ : 0 < δ ∨ (δ = 0 ∧ 1 / 2 < lam)) :
    β / Real.sqrt (α ^ 2 - β ^ 2) ^ 2 *
        (lam - 1 / 2 + Real.sqrt ((lam - 1 / 2) ^ 2 + δ ^ 2 * Real.sqrt (α ^ 2 - β ^ 2) ^ 2)) <
      median (ghMeasure lam α β δ) := by
  set γ := Real.sqrt (α ^ 2 - β ^ 2) with hγdef
  have hγ : 0 < γ ^ 2 := by
    have : 0 < γ := Real.sqrt_pos.2 (by nlinarith)
    positivity
  have h : 0 < δ ^ 2 ∨ 1 / 2 < lam := by
    rcases hδ with hδ | hδ
    · exact Or.inl (by positivity)
    · exact Or.inr hδ.2
  have h' : 0 < δ ^ 2 ∨ 0 < lam := by
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have := gig_prob lam δ γ hγ h'
  have : IsProbabilityMeasure (ghMeasure lam α β δ) :=
    Measure.isProbabilityMeasure_map (gh_map_measurable β).aemeasurable
  set ξ := (lam - 1 / 2 + Real.sqrt ((lam - 1 / 2) ^ 2 + δ ^ 2 * γ ^ 2)) / γ ^ 2 with hξ
  have ht : β / γ ^ 2 * (lam - 1 / 2 + Real.sqrt ((lam - 1 / 2) ^ 2 + δ ^ 2 * γ ^ 2)) = β * ξ := by
    rw [hξ]; ring
  rw [ht]
  apply lt_median_of_lt_half
  rw [gh_cdf, gig_integral lam δ γ hγ h']
  have hc := core lam (γ ^ 2) (δ ^ 2) β hγ (sq_nonneg δ) h hβ
  simp only at hc
  set f := fK lam (γ ^ 2) (δ ^ 2)
  set Ψ : ℝ → ℝ := fun w => Phi (β * ((ξ - w) / Real.sqrt w))
  have e1 : ∫ w in Ioi 0, f w * (gaussianReal 0 1).real
        (Prod.mk w ⁻¹' ((fun p : ℝ × ℝ => β * p.1 + Real.sqrt p.1 * p.2) ⁻¹' Iic (β * ξ))) =
      ∫ w in Ioi 0, ((Ψ w - 1 / 2) * f w + 1 / 2 * f w) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
    rw [slice_eq β (β * ξ) hw]
    have : (β * ξ - β * w) / Real.sqrt w = β * ((ξ - w) / Real.sqrt w) := by ring
    rw [this]
    simp only [Ψ, Phi]
    ring
  have hfi : IntegrableOn f (Ioi 0) := fK_integrableOn lam hγ (sq_nonneg δ) h'
  have hΨm : Measurable Ψ :=
    Phi_measurable.comp (by fun_prop : Measurable fun w : ℝ => β * ((ξ - w) / Real.sqrt w))
  have hgi : IntegrableOn (fun w => (Ψ w - 1 / 2) * f w) (Ioi 0) := by
    refine hfi.mono' ((hΨm.sub_const _).mul (fK_measurable _ _ _)).aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun w hw => ?_
    have h0 := Phi_nonneg (β * ((ξ - w) / Real.sqrt w))
    have h1 := Phi_le_one (β * ((ξ - w) / Real.sqrt w))
    have hf := fK_pos (η := lam) (A := γ ^ 2) (B := δ ^ 2) hw
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hf]
    have : |Ψ w - 1 / 2| ≤ 1 := by
      rw [abs_le]; simp only [Ψ]; constructor <;> linarith
    calc |Ψ w - 1 / 2| * f w ≤ 1 * f w := by gcongr
      _ = f w := one_mul _
  rw [e1, integral_add hgi (hfi.const_mul _), integral_const_mul]
  have hI : 0 < IK lam (γ ^ 2) (δ ^ 2) := IK_pos lam hγ (sq_nonneg δ) h'
  have hIdef : (∫ w in Ioi 0, f w) = IK lam (γ ^ 2) (δ ^ 2) := rfl
  rw [hIdef]
  have hc' : (∫ w in Ioi 0, (Ψ w - 1 / 2) * f w) < 0 := by
    have e : (fun w => (Ψ w - 1 / 2) * f w) =
        fun w => (Phi (β * (((lam - 1 / 2 + Real.sqrt ((lam - 1 / 2) ^ 2 + δ ^ 2 * γ ^ 2)) /
          γ ^ 2 - w) / Real.sqrt w)) - 1 / 2) * fK lam (γ ^ 2) (δ ^ 2) w := rfl
    rw [e]; exact hc
  rw [mul_add, inv_mul_eq_div, inv_mul_eq_div]
  have : (1 / 2 * IK lam (γ ^ 2) (δ ^ 2)) / IK lam (γ ^ 2) (δ ^ 2) = 1 / 2 := by
    field_simp
  rw [this]
  have : (∫ w in Ioi 0, (Ψ w - 1 / 2) * f w) / IK lam (γ ^ 2) (δ ^ 2) < 0 := div_neg_of_neg_of_pos hc' hI
  linarith

end GH

theorem E_gh (lam α β δ : ℝ) (hβ : 0 < β) (hβα : β < α) (hδ : 0 < δ ∨ (δ = 0 ∧ 1 / 2 < lam)) :
    β / Real.sqrt (α ^ 2 - β ^ 2) ^ 2 *
        (lam - 1 / 2 + Real.sqrt ((lam - 1 / 2) ^ 2 + δ ^ 2 * Real.sqrt (α ^ 2 - β ^ 2) ^ 2)) <
      median (ghMeasure lam α β δ) :=
  GH.gh_median_lower lam α β δ hβ hβα hδ




/-! ## Piece F, lane 5: `Med Γ(k, l) < (k/l) e^(-1/(3k))` and `(k - 1/3)/l < Med Γ(k, l)`.

The bounds are Berg and Pedersen's (Methods Appl. Anal. 13 (2006)) and Chen and Rubin's (Statist.
Probab. Lett. 4 (1986)). The elementary arguments formalized here are the Mac mini's
(hard-problems/arxiv-2002.01884-c2/F-gamma-elementary.md, 2026-12-30): for the first bound, the
substitution `t = (k/l) e^(-u)` and the pairing `b = β(a) = a - (2/3)(a + e^(-a) - 1)`; for the
second, `t = ((k - 1/3)/l) w³` and the reflection `w ↦ 2 - w`. -/

open Real Set MeasureTheory Filter Topology

namespace F

/-- `h(u) = u + e^(-u) - 1`. -/
noncomputable def hh (u : ℝ) : ℝ := u + exp (-u) - 1

/-- The substitution `β(a) = (a + 2(1 - e^(-a)))/3 = a - (2/3) h(a)`. -/
noncomputable def bb (a : ℝ) : ℝ := (a + 2 - 2 * exp (-a)) / 3

lemma hh_nonneg (u : ℝ) : 0 ≤ hh u := by
  unfold hh; linarith [add_one_le_exp (-u)]

lemma hh_pos {u : ℝ} (hu : u ≠ 0) : 0 < hh u := by
  unfold hh; linarith [add_one_lt_exp (neg_ne_zero.mpr hu)]

/-- `N(a) = 4a + 8a e^(-a) + 8 e^(-a) + 2 e^(-2a) - 10 ≥ 0` for `a ≥ 0`. -/
lemma N_nonneg {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ 4 * a + 8 * a * exp (-a) + 8 * exp (-a) + 2 * exp (-a) ^ 2 - 10 := by
  let N : ℝ → ℝ := fun a => 4 * a + 8 * a * exp (-a) + 8 * exp (-a) + 2 * exp (-a) ^ 2 - 10
  have hd : ∀ x, HasDerivAt N (8 * exp (-x) * (sinh x - x)) x := by
    intro x
    have he : HasDerivAt (fun x => exp (-x)) (-exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    have h := (((((hasDerivAt_id' x).const_mul 4).add
      (((hasDerivAt_id' x).const_mul 8).mul he)).add (he.const_mul 8)).add
      ((he.pow 2).const_mul 2)).sub_const 10
    refine h.congr_deriv ?_
    rw [sinh_eq]
    have : exp x * exp (-x) = 1 := by rw [← exp_add]; simp
    push_cast
    linear_combination (-4) * this
  have hmono : MonotoneOn N (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).hasDerivWithinAt) ?_
    intro x hx
    rw [interior_Ici] at hx
    have := self_le_sinh_iff.mpr (le_of_lt hx)
    have := exp_pos (-x)
    positivity
  have h0 : N 0 = 0 := by simp [N]; norm_num
  have := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ha) ha
  rw [h0] at this; exact this

/-- Key inequality: `e^(β(a)) ≥ (4a + e^(-a) + 2)/3` for `a ≥ 0`. -/
lemma key_exp {a : ℝ} (ha : 0 ≤ a) : (4 * a + exp (-a) + 2) / 3 ≤ exp (bb a) := by
  let Fn : ℝ → ℝ := fun a => bb a - log ((4 * a + exp (-a) + 2) / 3)
  have hpos : ∀ x, 0 ≤ x → 0 < (4 * x + exp (-x) + 2) / 3 := fun x hx => by
    have := exp_pos (-x); positivity
  have hd : ∀ x, 0 ≤ x → HasDerivAt Fn
      ((4 * x + 8 * x * exp (-x) + 8 * exp (-x) + 2 * exp (-x) ^ 2 - 10) /
        (3 * (4 * x + exp (-x) + 2))) x := by
    intro x hx
    have he : HasDerivAt (fun x => exp (-x)) (-exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    have hb : HasDerivAt bb ((1 + 2 * exp (-x)) / 3) x := by
      have := ((((hasDerivAt_id' x).add_const 2).sub (he.const_mul 2)).div_const 3)
      exact this.congr_deriv (by ring)
    have hq : HasDerivAt (fun x => (4 * x + exp (-x) + 2) / 3) ((4 - exp (-x)) / 3) x := by
      have := ((((hasDerivAt_id' x).const_mul 4).add he).add_const 2).div_const 3
      exact this.congr_deriv (by ring)
    have h := hb.sub (hq.log (hpos x hx).ne')
    refine h.congr_deriv ?_
    have : 0 < 4 * x + exp (-x) + 2 := by linarith [hpos x hx]
    field_simp
    ring
  have hmono : MonotoneOn Fn (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) ?_
    intro x hx
    rw [interior_Ici] at hx
    have h1 := N_nonneg (le_of_lt hx)
    have : 0 < 4 * x + exp (-x) + 2 := by have := exp_pos (-x); linarith [mem_Ioi.mp hx]
    positivity
  have h0 : Fn 0 = 0 := by simp [Fn, bb]; norm_num
  have h := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ha) ha
  rw [h0] at h
  have h2 : log ((4 * a + exp (-a) + 2) / 3) ≤ bb a := by simp only [Fn] at h; linarith
  calc (4 * a + exp (-a) + 2) / 3 = exp (log ((4 * a + exp (-a) + 2) / 3)) :=
        (exp_log (hpos a ha)).symm
    _ ≤ exp (bb a) := exp_le_exp.mpr h2

/-- `h(-β(a)) ≥ h(a)` for `a ≥ 0`. -/
lemma hh_bb {a : ℝ} (ha : 0 ≤ a) : hh a ≤ hh (-bb a) := by
  have := key_exp ha
  unfold hh; rw [neg_neg]; unfold bb at this ⊢; linarith

/-- The weight `e^(-k h(u))`. -/
noncomputable def E (k u : ℝ) : ℝ := exp (-k * hh u)

lemma E_pos (k u : ℝ) : 0 < E k u := exp_pos _

lemma E_le_one {k : ℝ} (hk : 0 < k) (u : ℝ) : E k u ≤ 1 := by
  unfold E; rw [exp_le_one_iff]; nlinarith [hh_nonneg u]

lemma E_lt_one {k : ℝ} (hk : 0 < k) {u : ℝ} (hu : u ≠ 0) : E k u < 1 := by
  unfold E; rw [exp_lt_one_iff]; nlinarith [hh_pos hu]

lemma E_zero (k : ℝ) : E k 0 = 1 := by simp [E, hh]

lemma continuous_hh : Continuous hh := by unfold hh; fun_prop

lemma continuous_E (k : ℝ) : Continuous (E k) := by unfold E; have := continuous_hh; fun_prop

lemma E_le_exp {k : ℝ} (hk : 0 < k) {u : ℝ} : E k u ≤ exp k * exp (-k * u) := by
  unfold E hh; rw [← exp_add, exp_le_exp]; nlinarith [exp_pos (-u)]

lemma E_neg_le_exp {k : ℝ} (hk : 0 < k) {v : ℝ} (hv : 0 ≤ v) :
    E k (-v) ≤ exp k * exp (-k * v) := by
  unfold E hh; rw [← exp_add, exp_le_exp, neg_neg]
  have := quadratic_le_exp_of_nonneg hv
  nlinarith [sq_nonneg (v - 1)]

lemma integrableOn_E {k : ℝ} (hk : 0 < k) : IntegrableOn (E k) (Ioi 0) := by
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hk).const_mul (exp k))
    (continuous_E k).aestronglyMeasurable.restrict ?_
  filter_upwards with u
  rw [Real.norm_of_nonneg (E_pos k u).le]; exact E_le_exp hk

lemma integrableOn_E_neg {k : ℝ} (hk : 0 < k) : IntegrableOn (fun v => E k (-v)) (Ioi 0) := by
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hk).const_mul (exp k))
    ((continuous_E k).comp continuous_neg).aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  rw [Real.norm_of_nonneg (E_pos k _).le]; exact E_neg_le_exp hk (le_of_lt hv)

lemma hasDerivAt_E (k a : ℝ) : HasDerivAt (E k) (-k * (1 - exp (-a)) * E k a) a := by
  have he : HasDerivAt (fun x => exp (-x)) (-exp (-a)) a := by
    simpa using (hasDerivAt_neg a).exp
  have hh' : HasDerivAt hh (1 - exp (-a)) a := by
    have := ((hasDerivAt_id' a).add he).sub_const 1
    exact this.congr_deriv (by ring)
  have := (hh'.const_mul (-k)).exp
  unfold E
  exact this.congr_deriv (by ring)

/-- `∫_0^∞ h'(a) e^(-k h(a)) da = 1/k`. -/
lemma integral_hh'_E {k : ℝ} (hk : 0 < k) :
    ∫ a in Ioi 0, (1 - exp (-a)) * E k a = 1 / k := by
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun a => -(1 / k) * E k a)
      ((1 - exp (-x)) * E k x) x := by
    intro x _
    exact ((hasDerivAt_E k x).const_mul (-(1 / k))).congr_deriv (by field_simp)
  have hint : IntegrableOn (fun a => (1 - exp (-a)) * E k a) (Ioi 0) := by
    refine Integrable.mono' (integrableOn_E hk)
      ((by fun_prop : Continuous (fun a => 1 - exp (-a))).mul (continuous_E k)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    have h1 : 0 ≤ 1 - exp (-a) := by
      rw [sub_nonneg, exp_le_one_iff]; linarith [mem_Ioi.mp ha]
    have h2 : 1 - exp (-a) ≤ 1 := by linarith [exp_pos (-a)]
    rw [Real.norm_of_nonneg (mul_nonneg h1 (E_pos k a).le)]
    nlinarith [E_pos k a]
  have hlim : Tendsto (fun a => -(1 / k) * E k a) atTop (𝓝 0) := by
    have h1 : Tendsto (fun a => exp k * exp (-k * a)) atTop (𝓝 0) := by
      have := (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hk)))
      simpa using this.const_mul (exp k)
    have h2 : Tendsto (E k) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
        (fun a => (E_pos k a).le) (fun a => E_le_exp hk)
    simpa using h2.const_mul (-(1 / k))
  rw [integral_Ioi_of_hasDerivAt_of_tendsto
    ((continuous_const.mul (continuous_E k)).continuousWithinAt) hd hint hlim]
  simp [E_zero]

lemma bb_strictMono : StrictMono bb := by
  intro a b hab
  unfold bb
  have := exp_lt_exp.mpr (neg_lt_neg hab)
  linarith

lemma continuous_bb : Continuous bb := by unfold bb; fun_prop

lemma hasDerivAt_bb (a : ℝ) : HasDerivAt bb ((1 + 2 * exp (-a)) / 3) a := by
  have he : HasDerivAt (fun x => exp (-x)) (-exp (-a)) a := by
    simpa using (hasDerivAt_neg a).exp
  exact ((((hasDerivAt_id' a).add_const 2).sub (he.const_mul 2)).div_const 3).congr_deriv
    (by ring)

lemma bb_zero : bb 0 = 0 := by simp [bb]

lemma image_bb : bb '' Ioi 0 = Ioi 0 := by
  ext y
  constructor
  · rintro ⟨a, ha, rfl⟩
    have := bb_strictMono ha; rw [bb_zero] at this; exact this
  · intro hy
    have hy : 0 < y := hy
    have h3 : y ≤ bb (3 * y) := by
      unfold bb
      have : exp (-(3 * y)) ≤ 1 := by rw [exp_le_one_iff]; linarith
      linarith
    obtain ⟨a, ha, hay⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ 3 * y)
      continuous_bb.continuousOn ⟨by rw [bb_zero]; exact hy.le, h3⟩
    refine ⟨a, ?_, hay⟩
    rcases (mem_Icc.mp ha).1.eq_or_lt with h | h
    · rw [← h, bb_zero] at hay; linarith
    · exact h

/-- `A₋ ≤ A₊ - 2/(3k)`. -/
lemma Aminus_le {k : ℝ} (hk : 0 < k) :
    ∫ v in Ioi 0, E k (-v) ≤ (∫ a in Ioi 0, E k a) - 2 / (3 * k) := by
  have hsub := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ)) (f := bb)
    (f' := fun a => (1 + 2 * exp (-a)) / 3) measurableSet_Ioi
    (fun a _ => (hasDerivAt_bb a).hasDerivWithinAt) bb_strictMono.injective.injOn
    (fun v => E k (-v))
  rw [image_bb] at hsub
  rw [hsub]
  have hpt : ∀ a ∈ Ioi (0 : ℝ), |(1 + 2 * exp (-a)) / 3| • E k (-bb a) ≤
      E k a - (2 / 3) * ((1 - exp (-a)) * E k a) := by
    intro a ha
    have hpos : 0 < (1 + 2 * exp (-a)) / 3 := by have := exp_pos (-a); positivity
    rw [smul_eq_mul, abs_of_pos hpos]
    have hle : E k (-bb a) ≤ E k a := by
      unfold E; rw [exp_le_exp]; nlinarith [hh_bb (le_of_lt (mem_Ioi.mp ha))]
    nlinarith [E_pos k a]
  have hint1 : IntegrableOn (fun a => (1 - exp (-a)) * E k a) (Ioi 0) := by
    refine Integrable.mono' (integrableOn_E hk)
      ((by fun_prop : Continuous (fun a => 1 - exp (-a))).mul (continuous_E k)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    have h1 : 0 ≤ 1 - exp (-a) := by
      rw [sub_nonneg, exp_le_one_iff]; linarith [mem_Ioi.mp ha]
    have h2 : 1 - exp (-a) ≤ 1 := by linarith [exp_pos (-a)]
    rw [Real.norm_of_nonneg (mul_nonneg h1 (E_pos k a).le)]
    nlinarith [E_pos k a]
  have hint2 : IntegrableOn (fun a => E k a - (2 / 3) * ((1 - exp (-a)) * E k a)) (Ioi 0) :=
    (integrableOn_E hk).sub (hint1.const_mul _)
  have hint3 : IntegrableOn (fun a => |(1 + 2 * exp (-a)) / 3| • E k (-bb a)) (Ioi 0) := by
    refine Integrable.mono' hint2 ?_ ?_
    · exact ((by fun_prop : Continuous (fun a => |(1 + 2 * exp (-a)) / 3|)).smul
        ((continuous_E k).comp (continuous_bb.neg))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
      rw [Real.norm_of_nonneg (smul_nonneg (abs_nonneg _) (E_pos k _).le)]
      exact hpt a ha
  calc ∫ a in Ioi 0, |(1 + 2 * exp (-a)) / 3| • E k (-bb a)
      ≤ ∫ a in Ioi 0, (E k a - (2 / 3) * ((1 - exp (-a)) * E k a)) :=
        setIntegral_mono_on hint3 hint2 measurableSet_Ioi hpt
    _ = (∫ a in Ioi 0, E k a) - 2 / (3 * k) := by
        rw [integral_sub (integrableOn_E hk) (hint1.const_mul _), integral_const_mul,
          integral_hh'_E hk]
        field_simp

/-- The core of the upper bound: with `c = 1/(3k)`,
`∫_0^c e^(-kh) + ∫_(-c)^0 e^(-kh(-v)) dv < A₊ - A₋`. -/
lemma core_upper {k : ℝ} (hk : 0 < k) :
    (∫ a in Ioc 0 (1 / (3 * k)), E k a) + (∫ v in Ioc (-(1 / (3 * k))) 0, E k (-v)) <
      (∫ a in Ioi 0, E k a) - ∫ v in Ioi 0, E k (-v) := by
  set c := 1 / (3 * k) with hc
  have hc0 : 0 < c := by positivity
  have h1 : ∫ a in Ioc 0 c, E k a < c := by
    rw [← intervalIntegral.integral_of_le hc0.le]
    have := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hc0
      (continuous_E k).continuousOn continuousOn_const (fun x _ => E_le_one hk x)
      ⟨c, ⟨hc0.le, le_rfl⟩, E_lt_one hk hc0.ne'⟩
    simpa using this
  have h2 : ∫ v in Ioc (-c) 0, E k (-v) ≤ c := by
    have hle := setIntegral_mono_on
      (((continuous_E k).comp continuous_neg).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (integrableOn_const (by simp) : IntegrableOn (fun _ => (1 : ℝ)) (Ioc (-c) 0))
      measurableSet_Ioc (fun v _ => E_le_one hk (-v))
    simp at hle
    rcases hle with h | h
    · exact h
    · linarith
  have h3 := Aminus_le hk
  have : 2 / (3 * k) = 2 * c := by rw [hc]; ring
  linarith

end F

open Real Set MeasureTheory Filter Topology ProbabilityTheory

namespace F

open OMA.S_arxiv_2002_01884_c2

lemma gamma_real_eq {k l : ℝ} (hk : 0 < k) (hl : 0 < l) {S : Set ℝ} (hS : MeasurableSet S) :
    (gammaMeasure k l).real S = ∫ x in S, gammaPDFReal k l x := by
  rw [measureReal_def, gammaMeasure, withDensity_apply _ hS,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (gammaPDFReal_nonneg hk hl))
      (measurable_gammaPDFReal k l).aestronglyMeasurable]
  rfl

/-- The normalizing constant `k^k e^(-k) / Γ(k)`. -/
noncomputable def C (k : ℝ) : ℝ := k ^ k * exp (-k) / Gamma k

lemma C_pos {k : ℝ} (hk : 0 < k) : 0 < C k := by
  unfold C; have := Gamma_pos_of_pos hk; positivity

lemma pdf_subst {k l : ℝ} (hk : 0 < k) (hl : 0 < l) (u : ℝ) :
    k / l * exp (-u) * gammaPDFReal k l (k / l * exp (-u)) = C k * E k u := by
  have hx : 0 < k / l * exp (-u) := by positivity
  rw [gammaPDFReal, if_pos hx.le, rpow_sub_one hx.ne', mul_rpow (by positivity) (exp_pos _).le,
    div_rpow hk.le hl.le, ← exp_mul]
  unfold C E hh
  have hG := Gamma_pos_of_pos hk
  have hlk : 0 < l ^ k := rpow_pos_of_pos hl k
  field_simp
  rw [← exp_add, ← exp_add]; congr 1; ring

lemma img_left {a c : ℝ} (ha : 0 < a) :
    (fun u => a * exp (-u)) '' Ioi c = Ioo 0 (a * exp (-c)) := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨by positivity, ?_⟩
    exact mul_lt_mul_of_pos_left (exp_lt_exp.mpr (neg_lt_neg hu)) ha
  · rintro ⟨hx0, hx1⟩
    refine ⟨-log (x / a), ?_, ?_⟩
    · have h1 : x / a < exp (-c) := by rw [div_lt_iff₀ ha]; linarith
      have h2 : log (x / a) < -c := by
        rw [log_lt_iff_lt_exp (by positivity)]; exact h1
      show c < -log (x / a); linarith
    · simp only [neg_neg]; rw [exp_log (by positivity)]; field_simp

lemma img_right {a c : ℝ} (ha : 0 < a) :
    (fun v => a * exp v) '' Ioi (-c) = Ioi (a * exp (-c)) := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact mul_lt_mul_of_pos_left (exp_lt_exp.mpr hv) ha
  · intro hx
    have hx : a * exp (-c) < x := hx
    have hx0 : 0 < x := lt_trans (by positivity) hx
    refine ⟨log (x / a), ?_, ?_⟩
    · have h1 : exp (-c) < x / a := by rw [lt_div_iff₀ ha]; linarith
      show -c < log (x / a)
      rw [lt_log_iff_exp_lt (by positivity)]; exact h1
    · simp only; rw [exp_log (by positivity)]; field_simp

lemma noAtom {k l : ℝ} (t : ℝ) : gammaMeasure k l {t} = 0 :=
  withDensity_absolutelyContinuous _ _ (Real.volume_singleton)

/-- Upper bound (Berg and Pedersen): `Med Γ(k, l) < (k/l) e^(-1/(3k))`. -/
theorem upper_exp (k l : ℝ) (hk : 0 < k) (hl : 0 < l) :
    median (gammaMeasure k l) < k / l * exp (-1 / (3 * k)) := by
  have := isProbabilityMeasure_gammaMeasure hk hl
  set c := 1 / (3 * k) with hc
  have hc0 : 0 < c := by positivity
  have hkl : 0 < k / l := by positivity
  set t0 := k / l * exp (-c) with ht0
  have hA : (gammaMeasure k l).real (Ioo 0 t0) = C k * ∫ a in Ioi c, E k a := by
    rw [gamma_real_eq hk hl measurableSet_Ioo, ht0, ← img_left hkl,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (f' := fun u => -(k / l * exp (-u)))
        (fun u _ => by
          have := ((hasDerivAt_neg u).exp.const_mul (k / l)).hasDerivWithinAt (s := Ioi c)
          exact this.congr_deriv (by ring))
        (fun u _ v _ h => by
          have := mul_left_cancel₀ hkl.ne' h
          simpa using this),
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
    simp only [smul_eq_mul, abs_neg, abs_of_pos (by positivity : 0 < k / l * exp (-u))]
    exact pdf_subst hk hl u
  have hB : (gammaMeasure k l).real (Ioi t0) = C k * ∫ v in Ioi (-c), E k (-v) := by
    rw [gamma_real_eq hk hl measurableSet_Ioi, ht0, ← img_right hkl,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (f' := fun v => k / l * exp v)
        (fun v _ => ((hasDerivAt_exp v).const_mul (k / l)).hasDerivWithinAt)
        (fun u _ v _ h => by
          have := mul_left_cancel₀ hkl.ne' h
          simpa using this),
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun v _ => ?_)
    simp only [smul_eq_mul, abs_of_pos (by positivity : 0 < k / l * exp v)]
    have := pdf_subst hk hl (-v)
    simpa only [neg_neg] using this
  have hsplit1 : ∫ a in Ioi c, E k a = (∫ a in Ioi 0, E k a) - ∫ a in Ioc 0 c, E k a := by
    rw [← Ioc_union_Ioi_eq_Ioi hc0.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((integrableOn_E hk).mono_set Ioc_subset_Ioi_self)
      ((integrableOn_E hk).mono_set (Ioi_subset_Ioi hc0.le))]
    ring
  have hsplit2 : ∫ v in Ioi (-c), E k (-v) =
      (∫ v in Ioc (-c) 0, E k (-v)) + ∫ v in Ioi 0, E k (-v) := by
    have hI : IntegrableOn (fun v => E k (-v)) (Ioc (-c) 0) volume :=
      (((continuous_E k).comp continuous_neg).integrableOn_Icc (μ := volume)).mono_set
        Ioc_subset_Icc_self
    rw [← Ioc_union_Ioi_eq_Ioi (by linarith : -c ≤ 0)]
    exact setIntegral_union (f := fun v => E k (-v)) Ioc_disjoint_Ioi_same measurableSet_Ioi
      hI (integrableOn_E_neg hk)
  have hcore := core_upper hk
  rw [← hc] at hcore
  have hlt : (gammaMeasure k l).real (Ioi t0) < (gammaMeasure k l).real (Ioo 0 t0) := by
    rw [hA, hB, hsplit1, hsplit2]
    exact mul_lt_mul_of_pos_left (by linarith) (C_pos hk)
  have hsum : (gammaMeasure k l).real (Ioo 0 t0) + (gammaMeasure k l).real (Ioi t0) ≤ 1 := by
    rw [← measureReal_union (Set.disjoint_left.mpr (fun x h1 h2 => by
      exact absurd (mem_Ioi.mp h2) (not_lt.mpr (le_of_lt h1.2)))) measurableSet_Ioi]
    exact measureReal_le_one
  have hIic : (gammaMeasure k l).real (Iic t0) = 1 - (gammaMeasure k l).real (Ioi t0) := by
    rw [← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi]
  have hmed := median_lt_of_half_lt (gammaMeasure k l) (noAtom t0) (by rw [hIic]; linarith)
  rw [ht0, hc] at hmed
  rwa [neg_div] at *

end F

open Real Set MeasureTheory Filter Topology ProbabilityTheory

namespace F

open OMA.S_arxiv_2002_01884_c2

/-- `2x + (2/3)x³ < log(1+x) - log(1-x)` for `0 < x < 1`. -/
lemma log_ratio_gt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    2 * x + 2 / 3 * x ^ 3 < log (1 + x) - log (1 - x) := by
  let G : ℝ → ℝ := fun x => log (1 + x) - log (1 - x) - 2 * x - 2 / 3 * x ^ 3
  have hd : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt G (2 * y ^ 4 / (1 - y ^ 2)) y := by
    intro y hy
    have h1 : 0 < 1 + y := by linarith [hy.1]
    have h2 : 0 < 1 - y := by linarith [hy.2]
    have ha := ((hasDerivAt_id' y).const_add 1).log h1.ne'
    have hb := ((hasDerivAt_id' y).const_sub 1).log h2.ne'
    have hc := (((ha.sub hb).sub ((hasDerivAt_id' y).const_mul 2)).sub
      ((hasDerivAt_pow 3 y).const_mul (2 / 3)))
    refine hc.congr_deriv ?_
    have : 0 < 1 - y ^ 2 := by nlinarith
    field_simp
    ring
  have hmono : StrictMonoOn G (Ico 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 1)
      (fun y hy => (hd y ⟨by linarith [hy.1], hy.2⟩).continuousAt.continuousWithinAt) ?_
    intro y hy
    rw [interior_Ico] at hy
    rw [(hd y ⟨by linarith [hy.1], hy.2⟩).deriv]
    have : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have : 0 < y := hy.1
    positivity
  have := hmono ⟨le_rfl, by norm_num⟩ ⟨hx0.le, hx1⟩ hx0
  simp only [G] at this
  norm_num at this
  linarith

/-- The cube-substituted weight `w^(3μ) e^(-μ w³)`. -/
noncomputable def Phi (μ w : ℝ) : ℝ := w ^ (3 * μ) * exp (-(μ * w ^ 3))

lemma Phi_reflect {μ w : ℝ} (hμ : 0 < μ) (hw0 : 0 < w) (hw1 : w ≤ 1) :
    Phi μ w ≤ Phi μ (2 - w) := by
  rcases hw1.eq_or_lt with h | h
  · rw [h]; norm_num
  have hx0 : 0 < 1 - w := by linarith
  have key := log_ratio_gt hx0 (by linarith)
  unfold Phi
  rw [rpow_def_of_pos hw0, rpow_def_of_pos (by linarith), ← exp_add, ← exp_add, exp_le_exp]
  rw [show 1 + (1 - w) = 2 - w by ring, show 1 - (1 - w) = w by ring] at key
  nlinarith [key]

lemma Phi_reflect_lt {μ : ℝ} (hμ : 0 < μ) : Phi μ (1 / 2) < Phi μ (2 - 1 / 2) := by
  have key := log_ratio_gt (x := 1 / 2) (by norm_num) (by norm_num)
  unfold Phi
  rw [rpow_def_of_pos (by norm_num), rpow_def_of_pos (by norm_num), ← exp_add, ← exp_add,
    exp_lt_exp]
  norm_num at key ⊢
  nlinarith [key]

lemma continuous_Phi {μ : ℝ} (hμ : 0 < μ) : Continuous (Phi μ) := by
  unfold Phi
  exact (continuous_rpow_const (by linarith)).mul (by fun_prop)

lemma pdf_cube {k l : ℝ} (hk : 1 / 3 < k) (hl : 0 < l) {w : ℝ} (hw : 0 < w) :
    |3 * ((k - 1 / 3) / l) * w ^ 2| • gammaPDFReal k l ((k - 1 / 3) / l * w ^ 3) =
      3 * (k - 1 / 3) ^ k / Gamma k * Phi (k - 1 / 3) w := by
  set μ := k - 1 / 3 with hμdef
  have hμ : 0 < μ := by rw [hμdef]; linarith
  have hk0 : 0 < k := by linarith
  have hx : 0 < μ / l * w ^ 3 := by positivity
  rw [smul_eq_mul, abs_of_pos (by positivity), gammaPDFReal, if_pos hx.le, rpow_sub_one hx.ne',
    mul_rpow (by positivity) (by positivity), div_rpow hμ.le hl.le]
  have h3 : (w ^ 3) ^ k = w ^ (3 * k) := by
    rw [← rpow_natCast_mul hw.le]; push_cast; ring_nf
  have h4 : w ^ (3 * μ) = w ^ (3 * k) / w := by
    rw [show 3 * μ = 3 * k - 1 by rw [hμdef]; ring, rpow_sub_one hw.ne']
  have h5 : l * (μ / l * w ^ 3) = μ * w ^ 3 := by field_simp
  unfold Phi
  rw [h3, h4, h5]
  have hG := Gamma_pos_of_pos hk0
  have hlk : 0 < l ^ k := rpow_pos_of_pos hl k
  field_simp

lemma img_cube {s a b : ℝ} (hs : 0 < s) (ha : 0 ≤ a) :
    (fun w => s * w ^ 3) '' Ioc a b = Ioc (s * a ^ 3) (s * b ^ 3) := by
  ext x
  constructor
  · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
    have hw0 : 0 ≤ w := by linarith
    exact ⟨mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hw1 ha (by norm_num)) hs,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw0 hw2 3) hs.le⟩
  · rintro ⟨hx1, hx2⟩
    have hx0 : 0 < x / s := by
      have : 0 ≤ s * a ^ 3 := by positivity
      exact div_pos (by linarith) hs
    set w := (x / s) ^ ((1 : ℝ) / 3) with hw
    have hw0 : 0 < w := rpow_pos_of_pos hx0 _
    have hw3 : w ^ 3 = x / s := by
      rw [hw, ← rpow_natCast, ← rpow_mul hx0.le]; norm_num
    refine ⟨w, ⟨?_, ?_⟩, ?_⟩
    · by_contra hcon; push Not at hcon
      have := pow_le_pow_left₀ hw0.le hcon 3
      rw [hw3, div_le_iff₀ hs] at this; linarith
    · by_contra hcon; push Not at hcon
      have hb : 0 ≤ b := by
        by_contra h; push Not at h
        have : b ^ 3 < 0 := Odd.pow_neg (by decide) h
        have : 0 ≤ s * a ^ 3 := by positivity
        nlinarith
      have := pow_lt_pow_left₀ hcon hb (by norm_num : (3 : ℕ) ≠ 0)
      rw [hw3, lt_div_iff₀ hs] at this; linarith
    · show s * w ^ 3 = x
      rw [hw3]; field_simp

lemma gamma_Iic_zero {k l : ℝ} (hk : 0 < k) (hl : 0 < l) : (gammaMeasure k l).real (Iic 0) = 0 := by
  rw [gamma_real_eq hk hl measurableSet_Iic, integral_Iic_eq_integral_Iio]
  refine setIntegral_eq_zero_of_forall_eq_zero (fun x hx => ?_)
  rw [gammaPDFReal, if_neg (not_le.mpr hx)]

lemma pos_median {k l : ℝ} (hk : 0 < k) (hl : 0 < l) : 0 < median (gammaMeasure k l) := by
  have := isProbabilityMeasure_gammaMeasure hk hl
  exact lt_median_of_lt_half (gammaMeasure k l) (by rw [gamma_Iic_zero hk hl]; norm_num)

/-- Chen and Rubin's lower bound: `(k - 1/3)/l < Med Γ(k, l)` for every `k > 0`. -/
theorem chenRubin_lower (k l : ℝ) (hk : 0 < k) (hl : 0 < l) :
    (k - 1 / 3) / l < median (gammaMeasure k l) := by
  have hP := isProbabilityMeasure_gammaMeasure hk hl
  rcases le_or_gt k (1 / 3) with hk3 | hk3
  · have : (k - 1 / 3) / l ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hl.le
    linarith [pos_median hk hl]
  set μ := k - 1 / 3 with hμdef
  have hμ : 0 < μ := by rw [hμdef]; linarith
  set s := μ / l with hsdef
  have hs : 0 < s := by positivity
  set K := 3 * μ ^ k / Gamma k with hK
  have hK0 : 0 < K := by have := Gamma_pos_of_pos hk; rw [hK]; positivity
  have hsub : ∀ a b : ℝ, 0 ≤ a → (gammaMeasure k l).real (Ioc (s * a ^ 3) (s * b ^ 3)) =
      K * ∫ w in Ioc a b, Phi μ w := by
    intro a b ha
    rw [gamma_real_eq hk hl measurableSet_Ioc, ← img_cube hs ha,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
        (f' := fun w => 3 * s * w ^ 2)
        (fun w _ => ((hasDerivAt_pow 3 w).const_mul s).hasDerivWithinAt.congr_deriv
          (by push_cast; ring))
        (fun u hu v hv h => by
          have h1 := mul_left_cancel₀ hs.ne' h
          have hu0 : 0 ≤ u := by linarith [hu.1]
          have hv0 : 0 ≤ v := by linarith [hv.1]
          exact (pow_left_inj₀ hu0 hv0 (by norm_num : (3 : ℕ) ≠ 0)).mp h1),
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc (fun w hw => ?_)
    have hw0 : 0 < w := lt_of_le_of_lt ha hw.1
    exact pdf_cube hk3 hl hw0
  have hleft := hsub 0 1 le_rfl
  have hright := hsub 1 2 zero_le_one
  norm_num at hleft hright
  have hcont := continuous_Phi hμ
  have hlt : ∫ w in Ioc 0 1, Phi μ w < ∫ w in Ioc 1 2, Phi μ w := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    have hrefl : ∫ w in (0 : ℝ)..1, Phi μ (2 - w) = ∫ w in (1 : ℝ)..2, Phi μ w := by
      rw [intervalIntegral.integral_comp_sub_left]; norm_num
    rw [← hrefl]
    exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
      hcont.continuousOn (hcont.comp (continuous_const.sub continuous_id)).continuousOn
      (fun w hw => Phi_reflect hμ hw.1 hw.2)
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, Phi_reflect_lt hμ⟩
  have hIic : (gammaMeasure k l).real (Iic s) = (gammaMeasure k l).real (Ioc 0 s) := by
    rw [← Iic_union_Ioc_eq_Iic hs.le, measureReal_union (Set.disjoint_left.mpr
      (fun x h1 h2 => absurd (mem_Iic.mp h1) (not_le.mpr h2.1))) measurableSet_Ioc,
      gamma_Iic_zero hk hl, zero_add]
  have hsum : (gammaMeasure k l).real (Iic s) + (gammaMeasure k l).real (Ioc s (s * 8)) ≤ 1 := by
    rw [← measureReal_union (Set.disjoint_left.mpr
      (fun x h1 h2 => absurd (mem_Iic.mp h1) (not_le.mpr h2.1))) measurableSet_Ioc]
    exact measureReal_le_one
  have h8 : (gammaMeasure k l).real (Ioc 0 s) < (gammaMeasure k l).real (Ioc s (s * 8)) := by
    rw [hleft, hright]; exact mul_lt_mul_of_pos_left hlt hK0
  have := lt_median_of_lt_half (gammaMeasure k l) (t := s) (by linarith)
  exact this

end F

/-! ## Bounds 3 and 4 of piece F (Mac mini thread). -/

namespace F

open OMA.S_arxiv_2002_01884_c2

open Real in
/-- `∫₀¹ exp (-y s) ds = (1 - exp (-y)) / y`. -/
lemma integral_exp_unit {y : ℝ} (hy : 0 < y) :
    ∫ s in (0 : ℝ)..1, Real.exp (-(y * s)) = (1 - Real.exp (-y)) / y := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s => -(Real.exp (-(y * s)) / y)) (Real.exp (-(y * s))) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ => -(y * s)) (-(y * 1)) s :=
      ((hasDerivAt_id' s).const_mul y).neg
    refine ((h1.exp.div_const y).neg).congr_deriv ?_
    rw [mul_one, mul_neg, neg_div, neg_neg, mul_div_assoc, div_self hy.ne', mul_one]
  have hc : IntervalIntegrable (fun s : ℝ => Real.exp (-(y * s))) volume 0 1 :=
    (by fun_prop : Continuous fun s : ℝ => Real.exp (-(y * s))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc]
  simp only [mul_one, mul_zero, neg_zero, Real.exp_zero]
  ring

/-- Concavity of `x ^ s` for `0 ≤ s ≤ 1`, integrated over `s`: if `exp (-T) + exp (-S) = 1` then
`(1 - exp (-T)) / T + (1 - exp (-S)) / S ≤ 1 / log 2`. -/
lemma mean_bound {T S : ℝ} (hT : 0 < T) (hS : 0 < S)
    (h : Real.exp (-T) + Real.exp (-S) = 1) :
    (1 - Real.exp (-T)) / T + (1 - Real.exp (-S)) / S ≤ 1 / Real.log 2 := by
  have hL : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hc : ∀ y : ℝ, IntervalIntegrable (fun s : ℝ => Real.exp (-(y * s))) volume 0 1 := fun y =>
    (by fun_prop : Continuous fun s : ℝ => Real.exp (-(y * s))).intervalIntegrable _ _
  have hpt : ∀ s ∈ Icc (0 : ℝ) 1,
      Real.exp (-(T * s)) + Real.exp (-(S * s)) ≤ 2 * Real.exp (-(Real.log 2 * s)) := by
    intro s hs
    have hconc := Real.concaveOn_rpow hs.1 hs.2
    have h2 := hconc.2 (show Real.exp (-T) ∈ Ici (0 : ℝ) from (Real.exp_pos _).le)
      (show Real.exp (-S) ∈ Ici (0 : ℝ) from (Real.exp_pos _).le)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at h2
    have h3 : (1 / 2 : ℝ) * Real.exp (-T) + 1 / 2 * Real.exp (-S) = 1 / 2 := by linarith
    rw [h3, ← Real.exp_mul, ← Real.exp_mul] at h2
    have h4 : ((1 / 2 : ℝ)) ^ s = Real.exp (-(Real.log 2 * s)) := by
      rw [Real.rpow_def_of_pos (by norm_num), one_div, Real.log_inv]
      ring_nf
    rw [h4] at h2
    have e1 : -T * s = -(T * s) := by ring
    have e2 : -S * s = -(S * s) := by ring
    rw [e1, e2] at h2
    linarith
  have hint := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    ((hc T).add (hc S)) ((hc (Real.log 2)).const_mul 2) hpt
  rw [intervalIntegral.integral_add (hc T) (hc S), intervalIntegral.integral_const_mul,
    integral_exp_unit hT, integral_exp_unit hS, integral_exp_unit hL,
    show Real.exp (-Real.log 2) = 1 / 2 by
      rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]] at hint
  refine hint.trans (le_of_eq ?_)
  field_simp
  norm_num

/-- The reflection `S = -log (1 - exp (-T))` of the exponential law. -/
noncomputable def refl (T : ℝ) : ℝ := -Real.log (1 - Real.exp (-T))

lemma one_sub_exp_pos {T : ℝ} (hT : 0 < T) : 0 < 1 - Real.exp (-T) := by
  have : Real.exp (-T) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  linarith

lemma exp_neg_refl {T : ℝ} (hT : 0 < T) : Real.exp (-refl T) = 1 - Real.exp (-T) := by
  rw [refl, neg_neg, Real.exp_log (one_sub_exp_pos hT)]

lemma refl_pos {T : ℝ} (hT : 0 < T) : 0 < refl T := by
  have h1 := one_sub_exp_pos hT
  have h2 : 1 - Real.exp (-T) < 1 := by linarith [Real.exp_pos (-T)]
  have := Real.log_neg h1 h2
  rw [refl]
  linarith

lemma hasDerivAt_refl {T : ℝ} (hT : 0 < T) :
    HasDerivAt refl (-(Real.exp (-T) / (1 - Real.exp (-T)))) T := by
  have h1 : HasDerivAt (fun T : ℝ => 1 - Real.exp (-T)) (Real.exp (-T)) T :=
    (((hasDerivAt_neg' T).exp).const_sub 1).congr_deriv (by ring)
  exact (h1.log (one_sub_exp_pos hT).ne').neg

lemma refl_log_two : refl (Real.log 2) = Real.log 2 := by
  rw [refl, Real.exp_neg, Real.exp_log (by norm_num), show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num,
    Real.log_inv, neg_neg]

/-- The one inequality behind bound 3: `log 2 * log (T / S) ≤ T - S` for `T ≥ log 2` and
`exp (-T) + exp (-S) = 1`. -/
lemma log_ratio_le {T : ℝ} (hT : Real.log 2 ≤ T) :
    Real.log 2 * (Real.log T - Real.log (refl T)) ≤ T - refl T := by
  have hL : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set Ψ : ℝ → ℝ := fun T => T - refl T - Real.log 2 * (Real.log T - Real.log (refl T)) with hΨ
  have hder : ∀ t : ℝ, 0 < t → HasDerivAt Ψ
      (1 - -(Real.exp (-t) / (1 - Real.exp (-t))) -
        Real.log 2 * (t⁻¹ - -(Real.exp (-t) / (1 - Real.exp (-t))) / refl t)) t := by
    intro t ht
    have h1 := hasDerivAt_refl ht
    exact ((hasDerivAt_id' t).sub h1).sub
      (((Real.hasDerivAt_log ht.ne').sub (h1.log (refl_pos ht).ne')).const_mul _)
  have hmono : MonotoneOn Ψ (Ici (Real.log 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) ?_ ?_ ?_
    · intro t ht
      exact (hder t (lt_of_lt_of_le hL ht)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (hder t (hL.trans ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 < t := hL.trans ht
      rw [(hder t ht0).deriv]
      have hE := one_sub_exp_pos ht0
      have hS := refl_pos ht0
      have hb := mean_bound ht0 hS (by rw [exp_neg_refl ht0]; ring)
      rw [exp_neg_refl ht0, show 1 - (1 - Real.exp (-t)) = Real.exp (-t) by ring] at hb
      have hb' : Real.log 2 * ((1 - Real.exp (-t)) / t + Real.exp (-t) / refl t) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hb hL.le
        rwa [mul_one_div_cancel hL.ne'] at this
      have key : 1 - -(Real.exp (-t) / (1 - Real.exp (-t))) -
          Real.log 2 * (t⁻¹ - -(Real.exp (-t) / (1 - Real.exp (-t))) / refl t) =
          (1 - Real.log 2 * ((1 - Real.exp (-t)) / t + Real.exp (-t) / refl t)) /
            (1 - Real.exp (-t)) := by
        field_simp
        ring
      rw [key]
      exact div_nonneg (by linarith) hE.le
  have h0 : Ψ (Real.log 2) = 0 := by
    simp only [hΨ, refl_log_two]
    ring
  have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hT) hT
  rw [h0] at this
  simp only [hΨ] at this
  linarith

lemma refl_le {T : ℝ} (hT : Real.log 2 ≤ T) : refl T ≤ Real.log 2 := by
  have hL : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Real.exp (-T) ≤ 2⁻¹ := by
    rw [← Real.exp_log (show (0 : ℝ) < 2⁻¹ by norm_num), Real.log_inv]
    exact Real.exp_le_exp.2 (by linarith)
  have h2 : Real.log 2⁻¹ ≤ Real.log (1 - Real.exp (-T)) :=
    Real.log_le_log (by norm_num) (by linarith)
  rw [Real.log_inv] at h2
  rw [refl]
  linarith

/-- Bound 3 in terms of the measure: at `x₀ = (k - 1 + log 2) / l` the gamma law has at least as
much mass on the left as on the right. -/
lemma mass_right_le {k l : ℝ} (hk : 1 ≤ k) (hl : 0 < l) :
    gammaMeasure k l (Ioi ((k - 1 + Real.log 2) / l)) ≤
      gammaMeasure k l (Iic ((k - 1 + Real.log 2) / l)) := by
  have hL : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hk0 : 0 < k := by linarith
  set x₀ : ℝ := (k - 1 + Real.log 2) / l with hx₀
  have hx₀pos : 0 < x₀ := div_pos (by linarith) hl
  set c : ℝ := x₀ / Real.log 2 with hc
  have hcpos : 0 < c := div_pos hx₀pos hL
  have hcL : c * Real.log 2 = x₀ := by rw [hc]; field_simp
  set τ : ℝ → ℝ := fun x => c * refl (x / c) with hτ
  set τ' : ℝ → ℝ := fun x => -(Real.exp (-(x / c)) / (1 - Real.exp (-(x / c)))) with hτ'
  have hT : ∀ x ∈ Ioi x₀, Real.log 2 ≤ x / c := by
    intro x hx
    rw [le_div_iff₀ hcpos, mul_comm, hcL]
    exact le_of_lt hx
  have hTpos : ∀ x ∈ Ioi x₀, 0 < x / c := fun x hx => lt_of_lt_of_le hL (hT x hx)
  have hder : ∀ x ∈ Ioi x₀, HasDerivWithinAt τ (τ' x) (Ioi x₀) x := by
    intro x hx
    have h1 : HasDerivAt (fun x : ℝ => x / c) (1 / c) x := (hasDerivAt_id' x).div_const c
    have h2 := ((hasDerivAt_refl (hTpos x hx)).comp x h1).const_mul c
    refine (HasDerivAt.congr_deriv h2 ?_).hasDerivWithinAt
    simp only [hτ']
    field_simp
  have hanti : AntitoneOn τ (Ioi x₀) := by
    intro x hx y hy hxy
    simp only [hτ]
    refine mul_le_mul_of_nonneg_left ?_ hcpos.le
    have h1 : x / c ≤ y / c := div_le_div_of_nonneg_right hxy hcpos.le
    have h2 : Real.exp (-(y / c)) ≤ Real.exp (-(x / c)) := Real.exp_le_exp.2 (by linarith)
    have h3 := Real.log_le_log (one_sub_exp_pos (hTpos x hx))
      (show 1 - Real.exp (-(x / c)) ≤ 1 - Real.exp (-(y / c)) by linarith)
    rw [refl, refl]
    linarith
  have himg : τ '' Ioi x₀ ⊆ Iic x₀ := by
    rintro _ ⟨x, hx, rfl⟩
    show c * refl (x / c) ≤ x₀
    rw [← hcL]
    exact mul_le_mul_of_nonneg_left (refl_le (hT x hx)) hcpos.le
  have hpt : ∀ x ∈ Ioi x₀, gammaPDF k l x ≤ ENNReal.ofReal (-τ' x) * gammaPDF k l (τ x) := by
    intro x hx
    have hx0 : 0 < x := hx₀pos.trans hx
    have hTx := hTpos x hx
    have hS := refl_pos hTx
    have hτpos : 0 < τ x := mul_pos hcpos hS
    have hE := one_sub_exp_pos hTx
    have hEdiv : 0 ≤ -τ' x := by
      simp only [hτ', neg_neg]
      exact div_nonneg (Real.exp_pos _).le hE.le
    rw [gammaPDF_of_nonneg hx0.le, gammaPDF_of_nonneg hτpos.le, ← ENNReal.ofReal_mul hEdiv]
    apply ENNReal.ofReal_le_ofReal
    have hC : 0 < l ^ k / Real.Gamma k := div_pos (Real.rpow_pos_of_pos hl _) (Real.Gamma_pos_of_pos hk0)
    -- the ratio of the two exponentials
    have hratio : -τ' x = Real.exp (-(x / c) + refl (x / c)) := by
      simp only [hτ', neg_neg]
      rw [Real.exp_add, ← exp_neg_refl hTx, Real.exp_neg (refl (x / c)), div_inv_eq_mul]
    have hkey := log_ratio_le (hT x hx)
    have hlog : (k - 1) * (Real.log x - Real.log (τ x)) ≤ (l - 1 / c) * (x - τ x) := by
      have h1 : Real.log x - Real.log (τ x) = Real.log (x / c) - Real.log (refl (x / c)) := by
        simp only [hτ]
        rw [Real.log_mul hcpos.ne' hS.ne', Real.log_div hx0.ne' hcpos.ne']
        ring
      have h2 : x - τ x = c * (x / c - refl (x / c)) := by
        simp only [hτ]
        field_simp
      have h3 : (l - 1 / c) * c = (k - 1) / Real.log 2 := by
        rw [hc, hx₀]
        have : k - 1 + Real.log 2 ≠ 0 := by linarith
        field_simp
        ring
      rw [h1, h2, ← mul_assoc, h3, div_mul_eq_mul_div, le_div_iff₀ hL]
      nlinarith [mul_le_mul_of_nonneg_left hkey (show 0 ≤ k - 1 by linarith)]
    have hexp : x ^ (k - 1) * Real.exp (-(l * x)) ≤
        Real.exp (-(x / c) + refl (x / c)) * (τ x ^ (k - 1) * Real.exp (-(l * τ x))) := by
      rw [Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hτpos, ← Real.exp_add, ← Real.exp_add,
        ← Real.exp_add]
      apply Real.exp_le_exp.2
      have h5 : refl (x / c) = τ x / c := by
        simp only [hτ]
        field_simp
      rw [h5]
      have h6 : (l - 1 / c) * (x - τ x) = l * x - l * τ x - x / c + τ x / c := by ring
      rw [h6] at hlog
      nlinarith [hlog]
    rw [hratio]
    calc l ^ k / Real.Gamma k * x ^ (k - 1) * Real.exp (-(l * x))
        = l ^ k / Real.Gamma k * (x ^ (k - 1) * Real.exp (-(l * x))) := by ring
      _ ≤ l ^ k / Real.Gamma k *
          (Real.exp (-(x / c) + refl (x / c)) * (τ x ^ (k - 1) * Real.exp (-(l * τ x)))) :=
          mul_le_mul_of_nonneg_left hexp hC.le
      _ = _ := by ring
  calc gammaMeasure k l (Ioi x₀) = ∫⁻ x in Ioi x₀, gammaPDF k l x := by
        rw [gammaMeasure, withDensity_apply _ measurableSet_Ioi]
    _ ≤ ∫⁻ x in Ioi x₀, ENNReal.ofReal (-τ' x) * gammaPDF k l (τ x) :=
        setLIntegral_mono' measurableSet_Ioi hpt
    _ = ∫⁻ x in τ '' Ioi x₀, gammaPDF k l x :=
        (lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn measurableSet_Ioi hder hanti _).symm
    _ ≤ ∫⁻ x in Iic x₀, gammaPDF k l x := lintegral_mono_set himg
    _ = gammaMeasure k l (Iic x₀) := by
        rw [gammaMeasure, withDensity_apply _ measurableSet_Iic]

/-- Bound 3 of piece F: `Med Γ(k, l) ≤ (k - 1 + log 2) / l` for `k ≥ 1`. -/
theorem median_le_add_log_two (k l : ℝ) (hk : 1 ≤ k) (hl : 0 < l) :
    median (gammaMeasure k l) ≤ (k - 1 + Real.log 2) / l := by
  have hk0 : 0 < k := by linarith
  have := isProbabilityMeasure_gammaMeasure hk0 hl
  apply median_le_of_half_le
  have h1 := mass_right_le hk hl
  have h2 : (gammaMeasure k l).real (Ioi ((k - 1 + Real.log 2) / l)) ≤
      (gammaMeasure k l).real (Iic ((k - 1 + Real.log 2) / l)) :=
    ENNReal.toReal_mono (measure_ne_top _ _) h1
  have h3 := probReal_compl_eq_one_sub (μ := gammaMeasure k l)
    (measurableSet_Iic (a := (k - 1 + Real.log 2) / l))
  rw [compl_Iic] at h3
  linarith

/-- `k ^ k ≤ Γ (k + 1)` for `0 < k < 1`: Hölder for `Γ` and weighted AM-GM. -/
lemma rpow_self_le_Gamma {k : ℝ} (hk : 0 < k) (hk1 : k < 1) : k ^ k ≤ Real.Gamma (1 + k) := by
  have hG : 0 < Real.Gamma (1 + k) := Real.Gamma_pos_of_pos (by linarith)
  have hP : 0 < (1 + k) ^ (1 - k) := Real.rpow_pos_of_pos (by linarith) _
  have h1 := Real.geom_mean_le_arith_mean2_weighted hk.le (show 0 ≤ 1 - k by linarith) hk.le
    (show 0 ≤ 1 + k by linarith) (by ring)
  have h1' : k ^ k * (1 + k) ^ (1 - k) ≤ 1 := h1.trans (le_of_eq (by ring))
  have h2 := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (show 0 < 1 + k by linarith)
    (show 0 < 1 + k + 1 by linarith) hk (show 0 < 1 - k by linarith) (by ring)
  have h3 : k * (1 + k) + (1 - k) * (1 + k + 1) = 2 := by ring
  rw [h3, Real.Gamma_two, Real.Gamma_add_one (show 1 + k ≠ 0 by linarith),
    Real.mul_rpow (by linarith) hG.le, mul_left_comm, ← Real.rpow_add hG,
    show k + (1 - k) = 1 by ring, Real.rpow_one] at h2
  have h4 : k ^ k * (1 + k) ^ (1 - k) ≤ Real.Gamma (1 + k) * (1 + k) ^ (1 - k) := by
    rw [mul_comm (Real.Gamma _)]
    exact h1'.trans h2
  exact le_of_mul_le_mul_right h4 hP

/-- Bound 4 for shapes below 1. -/
lemma exp_lower_of_lt_one {k l : ℝ} (hk : 0 < k) (hk1 : k < 1) (hl : 0 < l) :
    k / l * Real.exp (-Real.log 2 / k) < median (gammaMeasure k l) := by
  have := isProbabilityMeasure_gammaMeasure hk hl
  set x₀ : ℝ := k / l * Real.exp (-Real.log 2 / k) with hx₀
  have hx₀pos : 0 < x₀ := by positivity
  have hG : 0 < Real.Gamma k := Real.Gamma_pos_of_pos hk
  have hC : 0 < l ^ k / Real.Gamma k := div_pos (Real.rpow_pos_of_pos hl _) hG
  apply lt_median_of_lt_half
  -- the mass of `Iic x₀` is an integral over `Ioc 0 x₀`
  have hmass : gammaMeasure k l (Iic x₀) =
      ∫⁻ x in Ioc 0 x₀, ENNReal.ofReal (l ^ k / Real.Gamma k * x ^ (k - 1) * Real.exp (-(l * x))) := by
    rw [gammaMeasure, withDensity_apply _ measurableSet_Iic,
      lintegral_Iic_eq_lintegral_Iio_add_Icc _ hx₀pos.le, lintegral_gammaPDF_of_nonpos le_rfl,
      zero_add, setLIntegral_congr (Ioc_ae_eq_Icc (α := ℝ) (μ := volume)).symm]
    exact setLIntegral_congr_fun measurableSet_Ioc fun x hx => gammaPDF_of_nonneg hx.1.le
  have hint : IntegrableOn (fun x : ℝ => l ^ k / Real.Gamma k * x ^ (k - 1)) (Ioc 0 x₀) := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x₀)
      (show -1 < k - 1 by linarith)).const_mul (l ^ k / Real.Gamma k)
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hx₀pos.le] at this
  have hval : ∫⁻ x in Ioc 0 x₀, ENNReal.ofReal (l ^ k / Real.Gamma k * x ^ (k - 1)) =
      ENNReal.ofReal (l ^ k / Real.Gamma k * (x₀ ^ k / k)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint]
    · congr 1
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hx₀pos.le,
        integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hk.ne', sub_zero]
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun x hx => ?_)
      have := Real.rpow_pos_of_pos hx.1 (k - 1)
      positivity
  have hlt : gammaMeasure k l (Iic x₀) < ENNReal.ofReal (l ^ k / Real.Gamma k * (x₀ ^ k / k)) := by
    rw [← hval, hmass]
    refine setLIntegral_strict_mono measurableSet_Ioc ?_ (by fun_prop) ?_ ?_
    · rw [Real.volume_Ioc, sub_zero]
      simpa using hx₀pos
    · rw [← hmass]
      exact measure_ne_top _ _
    · refine ae_of_all _ fun x hx => ?_
      have hx1 := Real.rpow_pos_of_pos hx.1 (k - 1)
      have hp : 0 < l ^ k / Real.Gamma k * x ^ (k - 1) := mul_pos hC hx1
      rw [ENNReal.ofReal_lt_ofReal_iff hp]
      have : Real.exp (-(l * x)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith [mul_pos hl hx.1])
      nlinarith
  have hhalf : l ^ k / Real.Gamma k * (x₀ ^ k / k) ≤ 1 / 2 := by
    have hx : x₀ ^ k = k ^ k / l ^ k * (1 / 2) := by
      rw [hx₀, Real.mul_rpow (by positivity) (Real.exp_pos _).le, Real.div_rpow hk.le hl.le,
        ← Real.exp_mul, div_mul_cancel₀ _ hk.ne', Real.exp_neg, Real.exp_log (by norm_num), one_div]
    have hlk : 0 < l ^ k := Real.rpow_pos_of_pos hl _
    have hGk : Real.Gamma (1 + k) = k * Real.Gamma k := by
      rw [add_comm, Real.Gamma_add_one hk.ne']
    have hkk := rpow_self_le_Gamma hk hk1
    rw [hGk] at hkk
    have e : l ^ k / Real.Gamma k * (x₀ ^ k / k) = k ^ k / (k * Real.Gamma k) * (1 / 2) := by
      rw [hx]
      field_simp
    rw [e]
    have : k ^ k / (k * Real.Gamma k) ≤ 1 := (div_le_one (by positivity)).2 hkk
    linarith
  have h1 : gammaMeasure k l (Iic x₀) < ENNReal.ofReal (1 / 2) :=
    hlt.trans_le (ENNReal.ofReal_le_ofReal hhalf)
  have h2 := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 h1
  rwa [ENNReal.toReal_ofReal (by norm_num)] at h2

/-- Bound 4 of piece F: `(k / l) exp (-log 2 / k) < Med Γ(k, l)` for every `k > 0`. -/
theorem exp_lower (k l : ℝ) (hk : 0 < k) (hl : 0 < l) :
    k / l * Real.exp (-Real.log 2 / k) < median (gammaMeasure k l) := by
  rcases lt_or_ge k 1 with hk1 | hk1
  · exact exp_lower_of_lt_one hk hk1 hl
  · refine lt_of_le_of_lt ?_ (chenRubin_lower k l hk hl)
    have hy : 0 < 1 / k := by positivity
    have hy1 : 1 / k ≤ 1 := by rw [div_le_one hk]; exact hk1
    have h1 := Real.geom_mean_le_arith_mean2_weighted hy.le (show 0 ≤ 1 - 1 / k by linarith)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num) (by ring)
    have h2 : ((1 : ℝ) / 2) ^ (1 / k) = Real.exp (-Real.log 2 / k) := by
      rw [Real.rpow_def_of_pos (by norm_num), one_div (2 : ℝ), Real.log_inv]
      ring_nf
    rw [h2, Real.one_rpow, mul_one] at h1
    have h3 : k * Real.exp (-Real.log 2 / k) ≤ k - 1 / 3 := by
      have h4 := mul_le_mul_of_nonneg_left h1 hk.le
      have h5 : k * (1 / k * (1 / 2) + (1 - 1 / k) * 1) = k - 1 / 2 := by
        field_simp
        ring
      rw [h5] at h4
      linarith
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h3 hl.le

end F


/-- Piece F, as in lane 1's Interfaces.lean: four bounds for the gamma median. -/
theorem F_gamma (k l : ℝ) (hk : 0 < k) (hl : 0 < l) :
    k / l * Real.exp (-Real.log 2 / k) < median (gammaMeasure k l) ∧
    median (gammaMeasure k l) < k / l * Real.exp (-1 / (3 * k)) ∧
    (1 ≤ k → (k - 1 / 3) / l < median (gammaMeasure k l) ∧
      median (gammaMeasure k l) ≤ (k - 1 + Real.log 2) / l) :=
  ⟨F.exp_lower k l hk hl, F.upper_exp k l hk hl, fun h =>
    ⟨F.chenRubin_lower k l hk hl, F.median_le_add_log_two k l h hl⟩⟩




lemma gx_exp_neg_lt_quad {x : ℝ} (hx : 0 < x) : Real.exp (-x) < 1 - x + x ^ 2 / 2 := by
  have hP : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
    have := Real.sum_le_exp_of_nonneg hx.le 4
    simp [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  have hq : 0 < 1 - x + x ^ 2 / 2 := by nlinarith [sq_nonneg (x - 1)]
  have h1 : 1 < (1 - x + x ^ 2 / 2) * (1 + x + x ^ 2 / 2 + x ^ 3 / 6) := by
    nlinarith [pow_pos hx 3, pow_pos hx 4, pow_pos hx 5]
  have h2 : 1 < (1 - x + x ^ 2 / 2) * Real.exp x :=
    lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left hP hq.le)
  have h3 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos x, Real.exp_pos (-x)]

theorem G_exp_bounds (k : ℝ) (hk : 0 < k) :
    k - Real.log 2 < k * Real.exp (-Real.log 2 / k) ∧
    k * Real.exp (-1 / (3 * k)) < k - 1 / 3 + 1 / (18 * k) := by
  constructor
  · have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have := Real.add_one_lt_exp (show -Real.log 2 / k ≠ 0 by
      exact div_ne_zero (neg_ne_zero.2 hl.ne') hk.ne')
    have e : k * (-Real.log 2 / k + 1) = k - Real.log 2 := by field_simp; ring
    nlinarith
  · have hx : 0 < 1 / (3 * k) := by positivity
    have := gx_exp_neg_lt_quad hx
    have e1 : -(1 / (3 * k)) = -1 / (3 * k) := by ring
    rw [e1] at this
    have e2 : k * (1 - 1 / (3 * k) + (1 / (3 * k)) ^ 2 / 2) = k - 1 / 3 + 1 / (18 * k) := by
      field_simp; ring
    rw [← e2]
    exact mul_lt_mul_of_pos_left this hk



theorem main_of_pieces :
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
  refine ⟨fun r hr => ⟨(A_conj32 r hr).1, (A_conj32 r hr).2, B_conj33 r hr⟩, ?_, ?_, ?_⟩
  · intro r θ hr hθ
    obtain ⟨h1, h2, h3⟩ := C_vg r θ hr hθ
    refine ⟨h1, h2, fun σ hσ => ?_⟩
    obtain ⟨h4, h5⟩ := h3 σ hσ
    have hk : 0 < r / 2 := by linarith
    have hl : 0 < (2 * θ)⁻¹ := by positivity
    obtain ⟨-, F2, F3⟩ := F_gamma (r / 2) (2 * θ)⁻¹ hk hl
    obtain ⟨-, G2⟩ := G_exp_bounds (r / 2) hk
    have e1 : r / 2 / (2 * θ)⁻¹ * Real.exp (-1 / (3 * (r / 2))) =
        r * θ * Real.exp (-2 / (3 * r)) := by
      have : -1 / (3 * (r / 2)) = -2 / (3 * r) := by field_simp
      rw [this]; field_simp
    rw [e1] at F2
    refine ⟨h4, h5, h4.trans F2, ?_, fun h2r => ?_⟩
    · have e2 : -1 / (3 * (r / 2)) = -2 / (3 * r) := by field_simp
      rw [e2] at G2
      have := mul_lt_mul_of_pos_right G2 (show 0 < 2 * θ by positivity)
      have e3 : (r / 2 - 1 / 3 + 1 / (18 * (r / 2))) * (2 * θ) = (r - 2 / 3 + 2 / (9 * r)) * θ := by
        field_simp; ring
      rw [e3] at this
      calc r * θ * Real.exp (-2 / (3 * r)) = r / 2 * Real.exp (-2 / (3 * r)) * (2 * θ) := by ring
        _ < _ := this
    · obtain ⟨-, F4⟩ := F3 (by linarith)
      have e4 : (r / 2 - 1 + Real.log 2) / (2 * θ)⁻¹ = (r + 2 * Real.log 2 - 2) * θ := by
        field_simp; ring
      rw [e4] at F4
      exact (h4.trans_le F4).le
  · intro m φ hm hφ
    obtain ⟨h1, h2⟩ := D_mckay m φ hm hφ
    refine ⟨h1, fun c hc => ?_⟩
    obtain ⟨h3, h4⟩ := h2 c hc
    have hk1 : 0 < m + 1 / 2 := by linarith
    have hk2 : 0 < 2 * m + 1 := by linarith
    have hl1 : 0 < (2 * φ)⁻¹ := by positivity
    have hl2 : 0 < φ⁻¹ := by positivity
    obtain ⟨F11, -, F13⟩ := F_gamma (m + 1 / 2) (2 * φ)⁻¹ hk1 hl1
    obtain ⟨-, F22, F23⟩ := F_gamma (2 * m + 1) φ⁻¹ hk2 hl2
    obtain ⟨G11, -⟩ := G_exp_bounds (m + 1 / 2) hk1
    obtain ⟨-, G22⟩ := G_exp_bounds (2 * m + 1) hk2
    have eA : -Real.log 2 / (m + 1 / 2) = -2 * Real.log 2 / (2 * m + 1) := by
      field_simp
    rw [eA] at F11 G11
    set E1 := Real.exp (-2 * Real.log 2 / (2 * m + 1))
    set E2 := Real.exp (-1 / (3 * (2 * m + 1)))
    have e1 : (m + 1 / 2) / (2 * φ)⁻¹ * E1 = (2 * m + 1) * φ * E1 := by
      field_simp
    have e2 : (2 * m + 1) / φ⁻¹ * E2 = (2 * m + 1) * φ * E2 := by
      field_simp
    rw [e1] at F11
    rw [e2] at F22
    refine ⟨h3, h4, ?_, F11.trans h3, h4.trans F22, ?_, fun hm2 => ?_⟩
    · have := mul_lt_mul_of_pos_right G11 (show 0 < 2 * φ by positivity)
      calc (2 * m + 1 - 2 * Real.log 2) * φ = (m + 1 / 2 - Real.log 2) * (2 * φ) := by ring
        _ < (m + 1 / 2) * E1 * (2 * φ) := this
        _ = (2 * m + 1) * φ * E1 := by ring
    · have := mul_lt_mul_of_pos_right G22 hφ
      calc (2 * m + 1) * φ * E2 = (2 * m + 1) * E2 * φ := by ring
        _ < (2 * m + 1 - 1 / 3 + 1 / (18 * (2 * m + 1))) * φ := this
        _ = (2 * m + 2 / 3 + 1 / (18 * (2 * m + 1))) * φ := by ring
    · obtain ⟨F131, -⟩ := F13 (by linarith)
      obtain ⟨-, F232⟩ := F23 (by linarith)
      have e3 : (m + 1 / 2 - 1 / 3) / (2 * φ)⁻¹ = (2 * m + 1 / 3) * φ := by
        field_simp; ring
      have e4 : (2 * m + 1 - 1 + Real.log 2) / φ⁻¹ = (2 * m + Real.log 2) * φ := by
        field_simp; ring
      rw [e3] at F131
      rw [e4] at F232
      exact ⟨F131.trans h3, (h4.trans_le F232).le⟩
  · intro lam α β δ hβ hβα hδ
    exact E_gh lam α β δ hβ hβα hδ



end OMA.P_arxiv_2002_01884_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_01884_c2.main :=
  OMA.P_arxiv_2002_01884_c2.main_of_pieces
