import OMAStatements.S_mo_245620_c2

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace OMA.P_mo_245620_c2

/-! ### Part 1: Elementary calculus for the binary KL divergence and DKW martingale exponent -/

private noncomputable def binKL (p q : ℝ) : ℝ :=
  p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))

private lemma hd_one_sub (x : ℝ) : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
  have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
  have hfn : ((fun _ : ℝ => (1 : ℝ)) - id) = (fun t : ℝ => 1 - t) := rfl
  rw [hfn] at h
  simpa using h

private lemma hd_sub_c (x c : ℝ) : HasDerivAt (fun t : ℝ => t - c) 1 x := by
  simpa using (hasDerivAt_id x).sub_const c

private lemma hd_add_c (x c : ℝ) : HasDerivAt (fun t : ℝ => t + c) 1 x := by
  simpa using (hasDerivAt_id x).add_const c

private lemma ca_log_comp {f : ℝ → ℝ} {x : ℝ} (hf : ContinuousAt f x) (hne : f x ≠ 0) :
    ContinuousAt (fun t => Real.log (f t)) x :=
  (Real.continuousAt_log hne).comp hf

private lemma hd_log_comp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (hne : f x ≠ 0) :
    HasDerivAt (fun t => Real.log (f t)) (f' / f x) x := by
  have h := (Real.hasDerivAt_log hne).comp x hf
  change HasDerivAt (fun t => Real.log (f t)) ((f x)⁻¹ * f') x at h
  rw [show (f x)⁻¹ * f' = f' / f x by rw [div_eq_inv_mul]] at h
  exact h

private lemma hd_log_div_c {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    HasDerivAt (fun t : ℝ => Real.log (t / c)) (1 / x) x := by
  have hd : HasDerivAt (fun t : ℝ => t / c) (1 / c) x := by
    simpa using (hasDerivAt_id x).div_const c
  have h := hd_log_comp hd (div_pos hx hc).ne'
  convert h using 1
  field_simp [hx.ne', hc.ne']

private lemma hd_log_one_sub_div_c {x c : ℝ} (hx1 : 0 < 1 - x) (hc : 0 < c) :
    HasDerivAt (fun t : ℝ => Real.log ((1 - t) / c)) (-1 / (1 - x)) x := by
  have h := hd_log_comp ((hd_one_sub x).div_const c) (div_pos hx1 hc).ne'
  convert h using 1
  field_simp [hx1.ne', hc.ne']

/-- Binary Pinsker inequality: `kl(p, q) ≥ 2 (p - q)²` for `0 < q ≤ p < 1`. -/
private lemma pinsker_binKL {p q : ℝ} (hq : 0 < q) (hqp : q ≤ p) (hp : p < 1) :
    2 * (p - q) ^ 2 ≤ binKL p q := by
  let φ : ℝ → ℝ := fun x => binKL x q - 2 * (x - q) ^ 2
  let φ' : ℝ → ℝ := fun x =>
    Real.log (x / q) - Real.log ((1 - x) / (1 - q)) - 4 * (x - q)
  have hq1 : 0 < 1 - q := by linarith
  have hφ_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (φ' x) x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    have h1 : HasDerivAt (fun t : ℝ => t * Real.log (t / q)) (Real.log (x / q) + 1) x := by
      have hm := (hasDerivAt_id x).mul (hd_log_div_c hx0 hq)
      change HasDerivAt (fun t : ℝ => t * Real.log (t / q)) (1 * Real.log (x / q) + x * (1 / x)) x at hm
      convert hm using 1
      field_simp [hx0.ne']
    have h2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log ((1 - t) / (1 - q)))
        (-Real.log ((1 - x) / (1 - q)) - 1) x := by
      have hm := (hd_one_sub x).mul (hd_log_one_sub_div_c hx1 hq1)
      change HasDerivAt (fun t => (1 - t) * Real.log ((1 - t) / (1 - q))) _ x at hm
      convert hm using 1
      field_simp [hx1.ne']
      ring
    have h3 : HasDerivAt (fun t : ℝ => 2 * (t - q) ^ 2) (4 * (x - q)) x := by
      have hd := ((hd_sub_c x q).pow 2).const_mul 2
      change HasDerivAt (fun t => 2 * (t - q) ^ 2) _ x at hd
      convert hd using 1
      ring
    have hs := (h1.add h2).sub h3
    change HasDerivAt φ _ x at hs
    convert hs using 1
    simp only [φ']
    ring
  have hφ'_deriv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt φ' ((2 * x - 1) ^ 2 / (x * (1 - x))) x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    have h3 : HasDerivAt (fun t : ℝ => 4 * (t - q)) 4 x := by
      have hd := (hd_sub_c x q).const_mul 4
      change HasDerivAt (fun t => 4 * (t - q)) _ x at hd
      convert hd using 1
      ring
    have hs := ((hd_log_div_c hx0 hq).sub (hd_log_one_sub_div_c hx1 hq1)).sub h3
    change HasDerivAt φ' _ x at hs
    convert hs using 1
    field_simp [hx0.ne', hx1.ne']
    ring
  have hφ'_mono : MonotoneOn φ' (Icc q p) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc q p)
    · intro x hx
      have hxo : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hq hx.1, lt_of_le_of_lt hx.2 hp⟩
      exact (hφ'_deriv x hxo).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hxo : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hq hx.1, lt_trans hx.2 hp⟩
      exact (hφ'_deriv x hxo).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hxo : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hq hx.1, lt_trans hx.2 hp⟩
      rw [(hφ'_deriv x hxo).deriv]
      exact div_nonneg (sq_nonneg _) (mul_pos hxo.1 (by linarith [hxo.2])).le
  have hφ_mono : MonotoneOn φ (Icc q p) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc q p)
    · intro x hx
      have hxo : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hq hx.1, lt_of_le_of_lt hx.2 hp⟩
      exact (hφ_deriv x hxo).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hxo : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hq hx.1, lt_trans hx.2 hp⟩
      exact (hφ_deriv x hxo).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hxo : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hq hx.1, lt_trans hx.2 hp⟩
      rw [(hφ_deriv x hxo).deriv]
      have h0 : φ' q = 0 := by simp [φ', hq.ne', hq1.ne']
      rw [← h0]
      exact hφ'_mono ⟨le_rfl, hqp⟩ ⟨hx.1.le, hx.2.le⟩ hx.1.le
  have hle : φ q ≤ φ p := hφ_mono ⟨le_rfl, hqp⟩ ⟨hqp, le_rfl⟩ hqp
  have hφq : φ q = 0 := by simp [φ, binKL, hq.ne', hq1.ne']
  linarith

private lemma log_one_sub_le_neg_two_sq {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    Real.log (1 - ε) < -2 * ε ^ 2 := by
  let ψ : ℝ → ℝ := fun t => Real.log (1 - t) + 2 * t ^ 2
  have hψ_d : ∀ t ∈ Icc (0 : ℝ) ε, HasDerivAt ψ (-(2 * t - 1) ^ 2 / (1 - t)) t := by
    intro t ht
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have hd1 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - t)) t := by
      exact hd_log_comp (hd_one_sub t) h1t.ne'
    have hd2 : HasDerivAt (fun s : ℝ => 2 * s ^ 2) (4 * t) t := by
      have h := ((hasDerivAt_id t).pow 2).const_mul 2
      change HasDerivAt (fun s => 2 * s ^ 2) (2 * ((2 : ℕ) * t ^ (2 - 1) * 1)) t at h
      convert h using 1
      ring
    have hs := hd1.add hd2
    change HasDerivAt ψ _ t at hs
    convert hs using 1
    field_simp [h1t.ne']
    ring
  let c : ℝ := min ε (1 / 4 : ℝ)
  have hc_pos : 0 < c := lt_min hε (by norm_num)
  have hstrict : StrictAntiOn ψ (Icc 0 c) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 c)
    · intro t ht
      exact (hψ_d t ⟨ht.1, le_trans ht.2 (min_le_left _ _)⟩).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have htm : t ∈ Icc 0 ε := ⟨ht.1.le, le_trans ht.2.le (min_le_left _ _)⟩
      rw [(hψ_d t htm).deriv]
      have h1t : 0 < 1 - t := by linarith [htm.2]
      have htq : t < 1 / 4 := lt_of_lt_of_le ht.2 (min_le_right _ _)
      exact div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero (by linarith))) h1t
  have hanti : AntitoneOn ψ (Icc c ε) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc c ε)
    · intro t ht
      exact (hψ_d t ⟨le_trans hc_pos.le ht.1, ht.2⟩).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have htm : t ∈ Icc 0 ε := ⟨le_trans hc_pos.le ht.1.le, ht.2.le⟩
      exact (hψ_d t htm).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have htm : t ∈ Icc 0 ε := ⟨le_trans hc_pos.le ht.1.le, ht.2.le⟩
      rw [(hψ_d t htm).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by linarith [htm.2])
  have h1 : ψ c < ψ 0 := hstrict ⟨le_rfl, hc_pos.le⟩ ⟨hc_pos.le, le_rfl⟩ hc_pos
  have h2 : ψ ε ≤ ψ c := hanti ⟨le_rfl, min_le_left _ _⟩ ⟨min_le_left _ _, le_rfl⟩ (min_le_left _ _)
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  linarith

/-- Key calculus lemma (replacing Sion's minimax theorem in Le Boudec's DKW proof):
for `0 < ε < a ≤ 1`, there exists `λ > 0` such that
`log (1 + λ) - p * log (1 + λ / (p - ε)) ≤ -2 ε²` for all `p ∈ [a, 1]`. -/
private lemma exists_dkw_lambda {ε a : ℝ} (hε : 0 < ε) (hεa : ε < a) (ha1 : a ≤ 1) :
    ∃ l : ℝ, 0 < l ∧ ∀ p ∈ Icc a 1,
      Real.log (1 + l) - p * Real.log (1 + l / (p - ε)) ≤ -2 * ε ^ 2 := by
  have hε1 : ε < 1 := lt_of_lt_of_le hεa ha1
  have h1ε : 0 < 1 - ε := by linarith
  have hlt_log : Real.log (1 - ε) < -2 * ε ^ 2 := log_one_sub_le_neg_two_sq hε hε1
  rcases eq_or_lt_of_le ha1 with rfl | ha_lt1
  · let ρ := Real.exp (-2 * ε ^ 2)
    have hρ_gt : 1 - ε < ρ := (Real.log_lt_iff_lt_exp h1ε).mp hlt_log
    let l : ℝ := 1 / (ρ - (1 - ε))
    have hl : 0 < l := div_pos one_pos (by linarith)
    refine ⟨l, hl, fun p hp => ?_⟩
    have hp1 : p = 1 := le_antisymm hp.2 hp.1
    subst hp1
    rw [one_mul, ← Real.log_div (by linarith) (by positivity)]
    refine (Real.log_le_iff_le_exp (div_pos (by linarith) (by positivity))).mpr ?_
    rw [div_le_iff₀ (by positivity)]
    have hgoal : (1 + l) * (1 - ε) ≤ ρ * (1 - ε + l) := by
      have : l * (ρ - (1 - ε)) = 1 := by simp only [l]; field_simp [(by linarith : ρ - (1 - ε) ≠ 0)]
      nlinarith
    calc 1 + l = ((1 + l) * (1 - ε)) / (1 - ε) := by field_simp [h1ε.ne']
      _ ≤ (ρ * (1 - ε + l)) / (1 - ε) := div_le_div_of_nonneg_right hgoal h1ε.le
      _ = ρ * (1 + l / (1 - ε)) := by field_simp [h1ε.ne']
  let g : ℝ → ℝ → ℝ := fun l p =>
    Real.log (1 + l) - p * Real.log (1 + l / (p - ε))
  let f : ℝ → ℝ := fun p =>
    if p = 1 then Real.log (1 - ε) else -binKL p (p - ε)
  have hf_cont : ContinuousOn f (Icc a 1) := by
    intro p hp
    rcases lt_or_eq_of_le hp.2 with hp1 | rfl
    · have hpe : 0 < p - ε := by linarith [hp.1]
      have hp0 : 0 < p := by linarith
      have h1p : 0 < 1 - p := by linarith
      have h1pe : 0 < 1 - (p - ε) := by linarith
      have hev : f =ᶠ[𝓝[Icc a 1] p] fun t => -binKL t (t - ε) := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hp1)] with t ht
        exact if_neg (ne_of_lt ht)
      refine ContinuousWithinAt.congr_of_eventuallyEq ?_ hev (if_neg (ne_of_lt hp1))
      refine ContinuousAt.continuousWithinAt ?_
      have hc1 : ContinuousAt (fun t : ℝ => t * Real.log (t / (t - ε))) p := by
        have hq : ContinuousAt (fun t : ℝ => t / (t - ε)) p :=
          continuousAt_id.div (continuousAt_id.sub continuousAt_const) hpe.ne'
        have hl : ContinuousAt (fun t : ℝ => Real.log (t / (t - ε))) p :=
          ca_log_comp hq (div_pos hp0 hpe).ne'
        exact continuousAt_id.mul hl
      have hc2 : ContinuousAt (fun t : ℝ => (1 - t) * Real.log ((1 - t) / (1 - (t - ε)))) p := by
        have hs1 : ContinuousAt (fun t : ℝ => 1 - t) p := continuousAt_const.sub continuousAt_id
        have hs2 : ContinuousAt (fun t : ℝ => 1 - (t - ε)) p :=
          continuousAt_const.sub (continuousAt_id.sub continuousAt_const)
        have hq : ContinuousAt (fun t : ℝ => (1 - t) / (1 - (t - ε))) p := hs1.div hs2 h1pe.ne'
        have hl : ContinuousAt (fun t : ℝ => Real.log ((1 - t) / (1 - (t - ε)))) p :=
          ca_log_comp hq (div_pos h1p h1pe).ne'
        exact hs1.mul hl
      exact (hc1.add hc2).neg
    · rw [ContinuousWithinAt, show f 1 = Real.log (1 - ε) by simp [f]]
      have hlim1 : Tendsto (fun t : ℝ => t * Real.log (t / (t - ε))) (𝓝[Icc a 1] 1)
          (𝓝 (1 * Real.log (1 / (1 - ε)))) := by
        have hq : ContinuousAt (fun t : ℝ => t / (t - ε)) 1 :=
          continuousAt_id.div (continuousAt_id.sub continuousAt_const) h1ε.ne'
        have hl : ContinuousAt (fun t : ℝ => Real.log (t / (t - ε))) 1 :=
          ca_log_comp hq (div_pos one_pos h1ε).ne'
        exact (continuousAt_id.mul hl).continuousWithinAt
      have ht_zero : Tendsto (fun t : ℝ => 1 - t) (𝓝[Icc a 1] 1) (𝓝 0) := by
        have hc : ContinuousAt (fun t : ℝ => 1 - t) 1 := continuousAt_const.sub continuousAt_id
        have htw : Tendsto (fun t : ℝ => 1 - t) (𝓝[Icc a 1] 1) (𝓝 (1 - 1)) := hc.continuousWithinAt
        simpa using htw
      have hlim2a : Tendsto (fun t : ℝ => (1 - t) * Real.log (1 - t)) (𝓝[Icc a 1] 1) (𝓝 0) := by
        have hc : Tendsto (fun s : ℝ => s * Real.log s) (𝓝 0) (𝓝 (0 * Real.log 0)) :=
          Real.continuous_mul_log.tendsto 0
        have := hc.comp ht_zero
        change Tendsto (fun t : ℝ => (1 - t) * Real.log (1 - t)) (𝓝[Icc a 1] 1) (𝓝 (0 * Real.log 0)) at this
        simpa using this
      have hlim2b : Tendsto (fun t : ℝ => (1 - t) * Real.log (1 - (t - ε))) (𝓝[Icc a 1] 1) (𝓝 0) := by
        have hlg : Tendsto (fun t : ℝ => Real.log (1 - (t - ε))) (𝓝[Icc a 1] 1) (𝓝 (Real.log ε)) := by
          have hg : ContinuousAt (fun t : ℝ => 1 - (t - ε)) 1 :=
            continuousAt_const.sub (continuousAt_id.sub continuousAt_const)
          have hc : ContinuousAt (fun t : ℝ => Real.log (1 - (t - ε))) 1 :=
            ca_log_comp hg (by linarith : (1 : ℝ) - (1 - ε) ≠ 0)
          have htw : Tendsto (fun t : ℝ => Real.log (1 - (t - ε))) (𝓝[Icc a 1] 1) (𝓝 (Real.log (1 - (1 - ε)))) :=
            hc.continuousWithinAt
          simpa using htw
        simpa using ht_zero.mul hlg
      have hlim_neg : Tendsto (fun t : ℝ =>
          -(t * Real.log (t / (t - ε)) +
            ((1 - t) * Real.log (1 - t) - (1 - t) * Real.log (1 - (t - ε)))))
          (𝓝[Icc a 1] 1) (𝓝 (Real.log (1 - ε))) := by
        have := (hlim1.add (hlim2a.sub hlim2b)).neg
        convert this using 2
        rw [one_mul, Real.log_div one_ne_zero h1ε.ne', Real.log_one]
        ring
      refine hlim_neg.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      by_cases ht1 : t = 1
      · subst ht1
        simp [f]
      · have h1t : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)
        have h1te : 0 < 1 - (t - ε) := by linarith
        simp [f, ht1, binKL, Real.log_div h1t.ne' h1te.ne']; ring
  obtain ⟨pstar, hpstar_mem, hpstar_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, ha_lt1.le⟩ hf_cont
  have hf_le : ∀ p ∈ Icc a 1, f p ≤ -2 * ε ^ 2 := by
    intro p hp
    rcases lt_or_eq_of_le hp.2 with hp1 | rfl
    · simp only [f, if_neg (ne_of_lt hp1)]
      have hq : 0 < p - ε := by linarith [hp.1]
      linarith [pinsker_binKL hq (by linarith) hp1]
    · simp only [f, ↓reduceIte]
      exact hlt_log.le
  let f' : ℝ → ℝ := fun p =>
    -Real.log (p / (p - ε)) + Real.log ((1 - p) / (1 - p + ε)) +
      ε / (p - ε) + ε / (1 - p + ε)
  have hf_deriv : ∀ p ∈ Ico a 1, HasDerivAt f (f' p) p := by
    intro p hp
    have hpe : 0 < p - ε := by linarith [hp.1]
    have hp0 : 0 < p := by linarith
    have h1p : 0 < 1 - p := by linarith [hp.2]
    have h1pe : 0 < 1 - p + ε := by linarith
    have hev : f =ᶠ[𝓝 p] fun t => -binKL t (t - ε) := by
      filter_upwards [isOpen_Iio.mem_nhds hp.2] with t ht
      exact if_neg (ne_of_lt ht)
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have h1 : HasDerivAt (fun t : ℝ => t * Real.log (t / (t - ε)))
        (Real.log (p / (p - ε)) - ε / (p - ε)) p := by
      have hdq : HasDerivAt (fun t : ℝ => t / (t - ε)) (-ε / (p - ε) ^ 2) p := by
        have h := (hasDerivAt_id p).div (hd_sub_c p ε) hpe.ne'
        change HasDerivAt (fun t => t / (t - ε)) ((1 * (p - ε) - p * 1) / (p - ε) ^ 2) p at h
        convert h using 1
        field_simp [hpe.ne']
        ring
      have hdl := hd_log_comp hdq (div_pos hp0 hpe).ne'
      have hm := (hasDerivAt_id p).mul hdl
      change HasDerivAt (fun t => t * Real.log (t / (t - ε)))
        (1 * Real.log (p / (p - ε)) + p * (-ε / (p - ε) ^ 2 / (p / (p - ε)))) p at hm
      convert hm using 1
      field_simp [hp0.ne', hpe.ne']
      ring
    have h2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log ((1 - t) / (1 - (t - ε))))
        (-Real.log ((1 - p) / (1 - p + ε)) - ε / (1 - p + ε)) p := by
      have hsub1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) p := hd_one_sub p
      have hsub2 : HasDerivAt (fun t : ℝ => 1 - (t - ε)) (-1) p := by
        have h := (hasDerivAt_const p (1 : ℝ)).sub (hd_sub_c p ε)
        change HasDerivAt (fun t => 1 - (t - ε)) _ p at h
        convert h using 1
        ring
      have h1pe' : 1 - (p - ε) = 1 - p + ε := by ring
      have h1pe_pos : 0 < 1 - (p - ε) := by linarith
      have hdq : HasDerivAt (fun t : ℝ => (1 - t) / (1 - (t - ε)))
          (-ε / (1 - p + ε) ^ 2) p := by
        have h := hsub1.div hsub2 h1pe_pos.ne'
        change HasDerivAt (fun t => (1 - t) / (1 - (t - ε)))
          (((-1) * (1 - (p - ε)) - (1 - p) * (-1)) / (1 - (p - ε)) ^ 2) p at h
        convert h using 1
        rw [h1pe']
        ring
      have hdl := hd_log_comp hdq (div_pos h1p h1pe_pos).ne'
      have hm := hsub1.mul hdl
      change HasDerivAt (fun t => (1 - t) * Real.log ((1 - t) / (1 - (t - ε))))
        ((-1) * Real.log ((1 - p) / (1 - (p - ε))) +
          (1 - p) * (-ε / (1 - p + ε) ^ 2 / ((1 - p) / (1 - (p - ε))))) p at hm
      convert hm using 1
      rw [h1pe']
      field_simp [h1p.ne', h1pe.ne']
      ring
    have hs := (h1.add h2).neg
    change HasDerivAt (fun t => -binKL t (t - ε)) _ p at hs
    exact hs.congr_deriv (by
      show -(Real.log (p / (p - ε)) - ε / (p - ε) +
          (-Real.log ((1 - p) / (1 - p + ε)) - ε / (1 - p + ε))) =
        -Real.log (p / (p - ε)) + Real.log ((1 - p) / (1 - p + ε)) + ε / (p - ε) + ε / (1 - p + ε)
      ring)
  have hpstar_lt1 : pstar < 1 := by
    by_contra hge
    have hp1 : pstar = 1 := le_antisymm hpstar_mem.2 (not_lt.mp hge)
    have htend : Tendsto f' (𝓝[<] 1) atBot := by
      have hA : Tendsto (fun p : ℝ => -Real.log (p / (p - ε)) + ε / (p - ε) -
          Real.log (1 - p + ε) + ε / (1 - p + ε)) (𝓝[<] 1)
          (𝓝 (-Real.log (1 / (1 - ε)) + ε / (1 - ε) - Real.log ε + ε / ε)) := by
        have hsub_e : ContinuousAt (fun p : ℝ => p - ε) 1 := continuousAt_id.sub continuousAt_const
        have hq1 : ContinuousAt (fun p : ℝ => p / (p - ε)) 1 := continuousAt_id.div hsub_e h1ε.ne'
        have hl1 : ContinuousAt (fun p : ℝ => Real.log (p / (p - ε))) 1 :=
          ca_log_comp hq1 (div_pos one_pos h1ε).ne'
        have h1pe_c : ContinuousAt (fun p : ℝ => 1 - p + ε) 1 :=
          (continuousAt_const.sub continuousAt_id).add continuousAt_const
        have hl2 : ContinuousAt (fun p : ℝ => Real.log (1 - p + ε)) 1 :=
          ca_log_comp h1pe_c (by linarith : (1 : ℝ) - 1 + ε ≠ 0)
        have hca : ContinuousAt (fun p : ℝ => -Real.log (p / (p - ε)) + ε / (p - ε) -
            Real.log (1 - p + ε) + ε / (1 - p + ε)) 1 :=
          ((hl1.neg.add (continuousAt_const.div hsub_e h1ε.ne')).sub hl2).add
            (continuousAt_const.div h1pe_c (by linarith : (1 : ℝ) - 1 + ε ≠ 0))
        simpa using hca.tendsto.mono_left nhdsWithin_le_nhds
      have hB : Tendsto (fun p : ℝ => Real.log (1 - p)) (𝓝[<] 1) atBot := by
        refine Real.tendsto_log_nhdsGT_zero.comp ?_
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hc : ContinuousAt (fun p : ℝ => 1 - p) 1 := continuousAt_const.sub continuousAt_id
          have ht : Tendsto (fun p : ℝ => 1 - p) (𝓝[<] 1) (𝓝 (1 - 1)) :=
            hc.tendsto.mono_left nhdsWithin_le_nhds
          simpa using ht
        · filter_upwards [self_mem_nhdsWithin] with p hp
          exact sub_pos.mpr (mem_Iio.mp hp)
      refine (Filter.Tendsto.atBot_add hB hA).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with p hp1'
      have h1p : 0 < 1 - p := sub_pos.mpr hp1'
      have h1pe : 0 < 1 - p + ε := by linarith
      simp only [f', Real.log_div h1p.ne' h1pe.ne']
      ring
    have hneg_ev : ∀ᶠ p in 𝓝[<] 1, f' p < 0 := htend.eventually (eventually_lt_atBot 0)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hneg_ev
    obtain ⟨δ, hδ, hδ_neg⟩ := hneg_ev
    let p0 := max a (1 - δ / 2)
    have hp0_a : a ≤ p0 := le_max_left _ _
    have hp0_lt1 : p0 < 1 := max_lt ha_lt1 (by linarith)
    have hsm : StrictAntiOn f (Icc p0 1) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc p0 1)
      · exact hf_cont.mono (Icc_subset_Icc hp0_a le_rfl)
      · intro p hp
        rw [interior_Icc] at hp
        rw [(hf_deriv p ⟨le_trans hp0_a hp.1.le, hp.2⟩).deriv]
        have hdist : dist p 1 < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hp.2)]
          have : 1 - δ / 2 ≤ p0 := le_max_right _ _
          linarith [hp.1]
        exact hδ_neg hdist hp.2
    have hstrict : f 1 < f p0 := hsm ⟨le_rfl, hp0_lt1.le⟩ ⟨hp0_lt1.le, le_rfl⟩ hp0_lt1
    have hmax : f p0 ≤ f pstar := hpstar_max ⟨hp0_a, hp0_lt1.le⟩
    rw [hp1] at hmax
    linarith
  have h1ps : 0 < 1 - pstar := by linarith
  have hpse : 0 < pstar - ε := by linarith [hpstar_mem.1]
  have hps0 : 0 < pstar := by linarith
  let l : ℝ := ε / (1 - pstar)
  have hl : 0 < l := div_pos hε h1ps
  refine ⟨l, hl, ?_⟩
  have hg_pstar : g l pstar = f pstar := by
    have h1pe : 0 < 1 - pstar + ε := by linarith
    have h1l : 1 + l = (1 - pstar + ε) / (1 - pstar) := by
      simp only [l]; field_simp [h1ps.ne']
    have h2l : 1 + l / (pstar - ε) = pstar * (1 - pstar + ε) / ((pstar - ε) * (1 - pstar)) := by
      simp only [l]; field_simp [h1ps.ne', hpse.ne']; ring
    have hne : pstar ≠ 1 := ne_of_lt hpstar_lt1
    simp only [g, f, if_neg hne, binKL, h1l, h2l]
    rw [Real.log_div h1pe.ne' h1ps.ne',
        Real.log_div (mul_pos hps0 h1pe).ne' (mul_pos hpse h1ps).ne',
        Real.log_mul hps0.ne' h1pe.ne', Real.log_mul hpse.ne' h1ps.ne',
        Real.log_div hps0.ne' hpse.ne',
        show 1 - (pstar - ε) = 1 - pstar + ε by ring,
        Real.log_div h1ps.ne' h1pe.ne']
    ring
  let h : ℝ → ℝ := fun y => g l (y + ε)
  let h' : ℝ → ℝ := fun y =>
    -Real.log (y + l) + Real.log y - (y + ε) / (y + l) + (y + ε) / y
  let h'' : ℝ → ℝ := fun y =>
    -(l / (y ^ 2 * (y + l) ^ 2)) * (y * (2 * ε - l) + ε * l)
  have hh_deriv : ∀ y : ℝ, 0 < y → HasDerivAt h (h' y) y := by
    intro y hy
    have hyl : 0 < y + l := by linarith
    have heq : h =ᶠ[𝓝 y] fun t =>
        Real.log (1 + l) - (t + ε) * (Real.log (t + l) - Real.log t) := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
      have ht0 : 0 < t := mem_Ioi.mp ht
      have htl : 0 < t + l := by linarith
      simp only [h, g, add_sub_cancel_right]
      congr 2
      rw [show 1 + l / t = (t + l) / t by field_simp [ht0.ne']]
      exact Real.log_div htl.ne' ht0.ne'
    refine HasDerivAt.congr_of_eventuallyEq ?_ heq
    have hd1 : HasDerivAt (fun t : ℝ => t + ε) 1 y := hd_add_c y ε
    have hda : HasDerivAt (fun t : ℝ => Real.log (t + l)) (1 / (y + l)) y :=
      hd_log_comp (hd_add_c y l) hyl.ne'
    have hdb : HasDerivAt (fun t : ℝ => Real.log t) (1 / y) y := by
      simpa [one_div] using Real.hasDerivAt_log hy.ne'
    have hs := (hasDerivAt_const y (Real.log (1 + l))).sub (hd1.mul (hda.sub hdb))
    change HasDerivAt (fun t => Real.log (1 + l) - (t + ε) * (Real.log (t + l) - Real.log t)) _ y at hs
    exact hs.congr_deriv (by
      change 0 - (1 * (Real.log (y + l) - Real.log y) + (y + ε) * (1 / (y + l) - 1 / y)) =
        -Real.log (y + l) + Real.log y - (y + ε) / (y + l) + (y + ε) / y
      ring)
  have hh'_deriv : ∀ y : ℝ, 0 < y → HasDerivAt h' (h'' y) y := by
    intro y hy
    have hyl : 0 < y + l := by linarith
    have hd1 : HasDerivAt (fun t : ℝ => -Real.log (t + l)) (-1 / (y + l)) y := by
      have h := (hd_log_comp (hd_add_c y l) hyl.ne').neg
      change HasDerivAt (fun t => -Real.log (t + l)) _ y at h
      convert h using 1; ring
    have hd2 : HasDerivAt (fun t : ℝ => Real.log t) (1 / y) y := by
      simpa [one_div] using Real.hasDerivAt_log hy.ne'
    have hd3 : HasDerivAt (fun t : ℝ => (t + ε) / (t + l)) ((l - ε) / (y + l) ^ 2) y := by
      have h := (hd_add_c y ε).div (hd_add_c y l) hyl.ne'
      change HasDerivAt (fun t => (t + ε) / (t + l)) ((1 * (y + l) - (y + ε) * 1) / (y + l) ^ 2) y at h
      convert h using 1; ring
    have hd4 : HasDerivAt (fun t : ℝ => (t + ε) / t) (-ε / y ^ 2) y := by
      have h := (hd_add_c y ε).div (hasDerivAt_id y) hy.ne'
      change HasDerivAt (fun t => (t + ε) / t) ((1 * y - (y + ε) * 1) / y ^ 2) y at h
      convert h using 1; ring
    have hs := ((hd1.add hd2).sub hd3).add hd4
    change HasDerivAt h' _ y at hs
    convert hs using 1
    simp only [h'']
    field_simp [hy.ne', hyl.ne']
    ring
  let ystar : ℝ := pstar - ε
  have hystar : 0 < ystar := hpse
  have hprime_eq : h' ystar = f' pstar := by
    have h1pe : 0 < 1 - pstar + ε := by linarith
    have hyl : pstar - ε + l = pstar * (1 - pstar + ε) / (1 - pstar) := by
      simp only [l]; field_simp [h1ps.ne']; ring
    have hlog_eq : -Real.log (pstar - ε + l) + Real.log (pstar - ε) =
        -Real.log (pstar / (pstar - ε)) + Real.log ((1 - pstar) / (1 - pstar + ε)) := by
      rw [hyl, Real.log_div (mul_pos hps0 h1pe).ne' h1ps.ne',
          Real.log_mul hps0.ne' h1pe.ne',
          Real.log_div hps0.ne' hpse.ne',
          Real.log_div h1ps.ne' h1pe.ne']
      ring
    have hrat_eq : -(pstar / (pstar - ε + l)) + pstar / (pstar - ε) =
        ε / (pstar - ε) + ε / (1 - pstar + ε) := by
      rw [hyl]
      have hterm1 : pstar / (pstar * (1 - pstar + ε) / (1 - pstar)) =
          (1 - pstar) / (1 - pstar + ε) := by
        field_simp [hps0.ne', h1ps.ne', h1pe.ne']
      rw [hterm1]
      have ha : pstar / (pstar - ε) - ε / (pstar - ε) = 1 := by
        rw [← sub_div, div_self hpse.ne']
      have hb : (1 - pstar) / (1 - pstar + ε) + ε / (1 - pstar + ε) = 1 := by
        rw [← add_div, div_self h1pe.ne']
      linarith
    show -Real.log (pstar - ε + l) + Real.log (pstar - ε) -
        (pstar - ε + ε) / (pstar - ε + l) + (pstar - ε + ε) / (pstar - ε) =
      -Real.log (pstar / (pstar - ε)) + Real.log ((1 - pstar) / (1 - pstar + ε)) +
        ε / (pstar - ε) + ε / (1 - pstar + ε)
    rw [sub_add_cancel]
    linarith [hlog_eq, hrat_eq]
  have hf'_le : f' pstar ≤ 0 := by
    have hd := hasDerivAt_iff_tendsto_slope.mp (hf_deriv pstar ⟨hpstar_mem.1, hpstar_lt1⟩)
    have ht : Tendsto (slope f pstar) (𝓝[>] pstar) (𝓝 (f' pstar)) :=
      hd.mono_left (nhdsWithin_mono pstar (fun _ h => ne_of_gt h))
    refine le_of_tendsto ht ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hpstar_lt1),
                    self_mem_nhdsWithin] with t ht1 htp
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hpstar_max ⟨le_trans hpstar_mem.1 htp.le, ht1.le⟩))
      (sub_pos.mpr htp).le
  have hf'_eq_of_gt : a < pstar → f' pstar = 0 := by
    intro hagt
    apply le_antisymm hf'_le
    have hd := hasDerivAt_iff_tendsto_slope.mp (hf_deriv pstar ⟨hpstar_mem.1, hpstar_lt1⟩)
    have ht : Tendsto (slope f pstar) (𝓝[<] pstar) (𝓝 (f' pstar)) :=
      hd.mono_left (nhdsWithin_mono pstar (fun _ h => ne_of_lt h))
    refine ge_of_tendsto ht ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hagt),
                    self_mem_nhdsWithin] with t hta htp
    rw [slope_def_field]
    exact div_nonneg_of_nonpos
      (sub_nonpos.mpr (hpstar_max ⟨hta.le, le_trans htp.le hpstar_lt1.le⟩))
      (sub_neg.mpr htp).le
  have hh'_atTop : Tendsto h' atTop (𝓝 0) := by
    have hinv_l : Tendsto (fun y : ℝ => l / y) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hinv_e : Tendsto (fun y : ℝ => ε / y) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h1 : Tendsto (fun y : ℝ => Real.log (y / (y + l))) atTop (𝓝 0) := by
      have hr : Tendsto (fun y : ℝ => y / (y + l)) atTop (𝓝 1) := by
        have hd : Tendsto (fun y : ℝ => (1 : ℝ) / (1 + l / y)) atTop (𝓝 1) := by
          have h := (tendsto_const_nhds (x := (1 : ℝ))).div
            ((tendsto_const_nhds (x := (1 : ℝ))).add hinv_l) (by norm_num : (1 : ℝ) + 0 ≠ 0)
          change Tendsto (fun y : ℝ => (1 : ℝ) / (1 + l / y)) atTop (𝓝 (1 / (1 + 0))) at h
          simpa using h
        refine hd.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with y hy
        have hyl : 0 < y + l := by linarith
        field_simp [hy.ne', hyl.ne']
      have hcomp : Tendsto (fun y : ℝ => Real.log (y / (y + l))) atTop (𝓝 (Real.log 1)) :=
        (Real.continuousAt_log one_ne_zero).tendsto.comp hr
      simpa using hcomp
    have h2 : Tendsto (fun y : ℝ => (y + ε) / (y + l)) atTop (𝓝 1) := by
      have hd : Tendsto (fun y : ℝ => (1 + ε / y) / (1 + l / y)) atTop (𝓝 1) := by
        have h := ((tendsto_const_nhds (x := (1 : ℝ))).add hinv_e).div
          ((tendsto_const_nhds (x := (1 : ℝ))).add hinv_l) (by norm_num : (1 : ℝ) + 0 ≠ 0)
        change Tendsto (fun y : ℝ => (1 + ε / y) / (1 + l / y)) atTop (𝓝 ((1 + 0) / (1 + 0))) at h
        simpa using h
      refine hd.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with y hy
      have hyl : 0 < y + l := by linarith
      field_simp [hy.ne', hyl.ne']
    have h3 : Tendsto (fun y : ℝ => (y + ε) / y) atTop (𝓝 1) := by
      have hd : Tendsto (fun y : ℝ => 1 + ε / y) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add hinv_e
      refine hd.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with y hy
      field_simp [hy.ne']
    have hsum : Tendsto (fun y : ℝ => Real.log (y / (y + l)) - (y + ε) / (y + l) + (y + ε) / y) atTop (𝓝 0) := by
      simpa using (h1.sub h2).add h3
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    have hyl : 0 < y + l := by linarith
    simp only [h', Real.log_div hy.ne' hyl.ne']
    ring
  have hh_anti_right : ∀ y : ℝ, ystar ≤ y → h y ≤ h ystar := by
    have hh'_nonpos_right : ∀ z : ℝ, ystar ≤ z → h' z ≤ 0 := by
      by_cases hcase : l ≤ 2 * ε
      · have hanti' : AntitoneOn h' (Ioi 0) := by
          apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
          · intro t ht; exact (hh'_deriv t ht).continuousAt.continuousWithinAt
          · intro t ht; rw [interior_Ioi] at ht
            exact (hh'_deriv t ht).differentiableAt.differentiableWithinAt
          · intro t ht; rw [interior_Ioi] at ht
            have ht0 : 0 < t := mem_Ioi.mp ht
            rw [(hh'_deriv t ht0).deriv]
            have htl : 0 < t + l := by linarith
            have hfac : 0 ≤ t * (2 * ε - l) + ε * l := by
              nlinarith [mul_nonneg ht0.le (sub_nonneg.mpr hcase), mul_pos hε hl]
            exact mul_nonpos_of_nonpos_of_nonneg
              (neg_nonpos.mpr (div_nonneg hl.le (mul_pos (sq_pos_of_pos ht0) (sq_pos_of_pos htl)).le))
              hfac
        intro z hz
        exact le_trans (hanti' hystar (lt_of_lt_of_le hystar hz) hz) (hprime_eq ▸ hf'_le)
      · have hgt : 0 < l - 2 * ε := by linarith
        let y0 : ℝ := ε * l / (l - 2 * ε)
        have hy0 : 0 < y0 := div_pos (mul_pos hε hl) hgt
        have hanti_l : AntitoneOn h' (Ioc 0 y0) := by
          apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 y0)
          · intro t ht; exact (hh'_deriv t ht.1).continuousAt.continuousWithinAt
          · intro t ht; rw [interior_Ioc] at ht
            exact (hh'_deriv t ht.1).differentiableAt.differentiableWithinAt
          · intro t ht; rw [interior_Ioc] at ht
            rw [(hh'_deriv t ht.1).deriv]
            have htl : 0 < t + l := by linarith [ht.1]
            have hfac : 0 ≤ t * (2 * ε - l) + ε * l := by
              have : t * (l - 2 * ε) < ε * l := (lt_div_iff₀ hgt).mp ht.2
              linarith
            exact mul_nonpos_of_nonpos_of_nonneg
              (neg_nonpos.mpr (div_nonneg hl.le (mul_pos (sq_pos_of_pos ht.1) (sq_pos_of_pos htl)).le))
              hfac
        have hmono_r : MonotoneOn h' (Ici y0) := by
          apply monotoneOn_of_deriv_nonneg (convex_Ici y0)
          · intro t ht; exact (hh'_deriv t (lt_of_lt_of_le hy0 ht)).continuousAt.continuousWithinAt
          · intro t ht; rw [interior_Ici] at ht
            exact (hh'_deriv t (lt_trans hy0 ht)).differentiableAt.differentiableWithinAt
          · intro t ht; rw [interior_Ici] at ht
            rw [(hh'_deriv t (lt_trans hy0 ht)).deriv]
            have ht0 : 0 < t := lt_trans hy0 ht
            have htl : 0 < t + l := by linarith
            have hfac : t * (2 * ε - l) + ε * l ≤ 0 := by
              have : ε * l < t * (l - 2 * ε) := (div_lt_iff₀ hgt).mp ht
              linarith
            exact mul_nonneg_of_nonpos_of_nonpos
              (neg_nonpos.mpr (div_nonneg hl.le (mul_pos (sq_pos_of_pos ht0) (sq_pos_of_pos htl)).le))
              hfac
        have hnonpos_r : ∀ z : ℝ, y0 ≤ z → h' z ≤ 0 := fun z hz =>
          ge_of_tendsto hh'_atTop (by
            filter_upwards [eventually_ge_atTop z] with w hw
            exact hmono_r hz (le_trans hz hw) hw)
        intro z hz
        rcases le_or_gt y0 z with hzy0 | hzy0
        · exact hnonpos_r z hzy0
        · have hy0_gt : ystar < y0 := lt_of_le_of_lt hz hzy0
          exact le_trans (hanti_l ⟨hystar, hy0_gt.le⟩ ⟨lt_of_lt_of_le hystar hz, hzy0.le⟩ hz)
            (hprime_eq ▸ hf'_le)
    intro y hy
    have hanti : AntitoneOn h (Ici ystar) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici ystar)
      · intro t ht; exact (hh_deriv t (lt_of_lt_of_le hystar ht)).continuousAt.continuousWithinAt
      · intro t ht; rw [interior_Ici] at ht
        exact (hh_deriv t (lt_trans hystar ht)).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Ici] at ht
        rw [(hh_deriv t (lt_trans hystar ht)).deriv]
        exact hh'_nonpos_right t ht.le
    exact hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy) hy
  have hh_mono_left : ∀ y : ℝ, a - ε ≤ y → y ≤ ystar → h y ≤ h ystar := by
    intro y hya hyy
    rcases eq_or_lt_of_le hyy with rfl | hylt
    · exact le_rfl
    have hagt : a < pstar := by simp only [ystar] at hylt; linarith
    have hf0 : f' pstar = 0 := hf'_eq_of_gt hagt
    have hh'0 : h' ystar = 0 := hprime_eq.trans hf0
    have hnonneg_l : ∀ z : ℝ, 0 < z → z ≤ ystar → 0 ≤ h' z := by
      by_cases hcase : l ≤ 2 * ε
      · have hanti' : AntitoneOn h' (Ioi 0) := by
          apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
          · intro t ht; exact (hh'_deriv t ht).continuousAt.continuousWithinAt
          · intro t ht; rw [interior_Ioi] at ht
            exact (hh'_deriv t ht).differentiableAt.differentiableWithinAt
          · intro t ht; rw [interior_Ioi] at ht
            have ht0 : 0 < t := mem_Ioi.mp ht
            rw [(hh'_deriv t ht0).deriv]
            have htl : 0 < t + l := by linarith
            have hfac : 0 ≤ t * (2 * ε - l) + ε * l := by
              nlinarith [mul_nonneg ht0.le (sub_nonneg.mpr hcase), mul_pos hε hl]
            exact mul_nonpos_of_nonpos_of_nonneg
              (neg_nonpos.mpr (div_nonneg hl.le (mul_pos (sq_pos_of_pos ht0) (sq_pos_of_pos htl)).le))
              hfac
        intro z hz0 hzy
        rw [← hh'0]
        exact hanti' hz0 hystar hzy
      · have hgt : 0 < l - 2 * ε := by linarith
        let y0 : ℝ := ε * l / (l - 2 * ε)
        have hy0 : 0 < y0 := div_pos (mul_pos hε hl) hgt
        have hanti_l : AntitoneOn h' (Ioc 0 y0) := by
          apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 y0)
          · intro t ht; exact (hh'_deriv t ht.1).continuousAt.continuousWithinAt
          · intro t ht; rw [interior_Ioc] at ht
            exact (hh'_deriv t ht.1).differentiableAt.differentiableWithinAt
          · intro t ht; rw [interior_Ioc] at ht
            rw [(hh'_deriv t ht.1).deriv]
            have htl : 0 < t + l := by linarith [ht.1]
            have hfac : 0 ≤ t * (2 * ε - l) + ε * l := by
              have : t * (l - 2 * ε) < ε * l := (lt_div_iff₀ hgt).mp ht.2
              linarith
            exact mul_nonpos_of_nonpos_of_nonneg
              (neg_nonpos.mpr (div_nonneg hl.le (mul_pos (sq_pos_of_pos ht.1) (sq_pos_of_pos htl)).le))
              hfac
        have hmono_r : StrictMonoOn h' (Ici y0) := by
          apply strictMonoOn_of_deriv_pos (convex_Ici y0)
          · intro t ht; exact (hh'_deriv t (lt_of_lt_of_le hy0 ht)).continuousAt.continuousWithinAt
          · intro t ht; rw [interior_Ici] at ht
            rw [(hh'_deriv t (lt_trans hy0 ht)).deriv]
            have ht0 : 0 < t := lt_trans hy0 ht
            have htl : 0 < t + l := by linarith
            have hfac : t * (2 * ε - l) + ε * l < 0 := by
              have : ε * l < t * (l - 2 * ε) := (div_lt_iff₀ hgt).mp ht
              linarith
            exact mul_pos_of_neg_of_neg
              (neg_neg_of_pos (div_pos hl (mul_pos (sq_pos_of_pos ht0) (sq_pos_of_pos htl))))
              hfac
        have hys_lt_y0 : ystar < y0 := by
          by_contra hge
          have hge' : y0 ≤ ystar := not_lt.mp hge
          have hys1 : y0 ≤ ystar + 1 := by linarith
          have hlt : h' ystar < h' (ystar + 1) := hmono_r hge' hys1 (by linarith)
          have hle0 : h' (ystar + 1) ≤ 0 := ge_of_tendsto hh'_atTop (by
            filter_upwards [eventually_ge_atTop (ystar + 1)] with w hw
            exact hmono_r.monotoneOn hys1 (le_trans hys1 hw) hw)
          linarith
        intro z hz0 hzy
        rw [← hh'0]
        exact hanti_l ⟨hz0, le_trans hzy hys_lt_y0.le⟩ ⟨hystar, hys_lt_y0.le⟩ hzy
    have hmono : MonotoneOn h (Icc (a - ε) ystar) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc (a - ε) ystar)
      · intro t ht; exact (hh_deriv t (by linarith [ht.1])).continuousAt.continuousWithinAt
      · intro t ht; rw [interior_Icc] at ht
        exact (hh_deriv t (by linarith [ht.1])).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht
        rw [(hh_deriv t (by linarith [ht.1])).deriv]
        exact hnonneg_l t (by linarith [ht.1]) ht.2.le
    exact hmono ⟨hya, hyy⟩ ⟨by linarith [hpstar_mem.1], le_rfl⟩ hyy
  intro p hp
  have heq : Real.log (1 + l) - p * Real.log (1 + l / (p - ε)) = h (p - ε) := by simp [h, g]
  rw [heq]
  have hle_ps : h (p - ε) ≤ h ystar := by
    rcases le_or_gt ystar (p - ε) with hge | hlt
    · exact hh_anti_right (p - ε) hge
    · exact hh_mono_left (p - ε) (by linarith [hp.1]) hlt.le
  calc h (p - ε) ≤ h ystar := hle_ps
    _ = g l pstar := by simp [h, ystar]
    _ = f pstar := hg_pstar
    _ ≤ -2 * ε ^ 2 := hf_le pstar hpstar_mem

/-! ### Part 2: Finite discrete reverse-martingale maximal inequality -/

private lemma dkw_finite_bound {m K : ℕ} (_hm : 0 < m) {u : Fin (K + 1) → ℝ} {l : ℝ}
    (hl : 0 < l)
    (hu_pos : 0 < u 0)
    (hu_mono : Monotone u)
    (_hu_lt1 : u (Fin.last K) ≤ 1)
    {p : Fin (K + 2) → ℝ}
    (hp_nonneg : ∀ j, 0 ≤ p j)
    (hp_prefix : ∀ r : Fin (K + 1),
      ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 2) => j.val ≤ r.val), p j = u r)
    (hp_sum : ∑ j : Fin (K + 2), p j = 1)
    (T : ℕ → ℝ) (_hT : ∀ r : Fin (K + 1), T r.val = (1 + l / u r) ^ (m - K + r.val))
    {δstar : ℝ} (hδ_pos : 0 < δstar)
    (hδ_le : ∀ r : Fin (K + 1), δstar ≤ (1 + l / u r) ^ (m - K + r.val)) :
    ∑ c ∈ Finset.univ.filter (fun c : Fin m → Fin (K + 2) =>
        ∃ r : Fin (K + 1),
          m - K + r.val ≤ (Finset.univ.filter (fun k : Fin m => (c k).val ≤ r.val)).card),
      ∏ k : Fin m, p (c k) ≤ (1 + l) ^ m / δstar := by
  let w : (Fin m → Fin (K + 2)) → ℝ := fun c => ∏ k : Fin m, p (c k)
  let M : Fin (K + 1) → (Fin m → Fin (K + 2)) → ℝ := fun r c =>
    (1 + l / u r) ^ (Finset.univ.filter (fun k : Fin m => (c k).val ≤ r.val)).card
  have hw_nonneg : ∀ c, 0 ≤ w c := fun c => Finset.prod_nonneg (fun k _ => hp_nonneg (c k))
  have hM0_nonneg : ∀ c, 0 ≤ M 0 c := fun c =>
    pow_nonneg (by positivity) _
  -- Step A: `∑ c, M 0 c * w c = (1 + l) ^ m`.
  have hsum_M0 : ∑ c : Fin m → Fin (K + 2), M 0 c * w c = (1 + l) ^ m := by
    let q : Fin (K + 2) → ℝ := fun j =>
      if j.val = 0 then (1 + l / u 0) * p j else p j
    have hterm : ∀ c : Fin m → Fin (K + 2), M 0 c * w c = ∏ k : Fin m, q (c k) := by
      intro c
      simp only [M, w]
      have hcard : (1 + l / u 0) ^ (Finset.univ.filter (fun k : Fin m => (c k).val ≤ (0 : Fin (K + 1)).val)).card =
          ∏ k : Fin m, (if (c k).val = 0 then 1 + l / u 0 else 1) := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        congr 2; ext k; simp
      rw [hcard, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun k _ => ?_)
      simp only [q]
      split_ifs <;> ring
    simp_rw [hterm]
    rw [← Fintype.prod_sum]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    have hq_sum : ∑ j : Fin (K + 2), q j = (l / u 0) * p 0 + ∑ j : Fin (K + 2), p j := by
      have : ∀ j : Fin (K + 2), q j = p j + if j = 0 then (l / u 0) * p 0 else 0 := by
        intro j
        simp only [q]
        by_cases hj : j = 0
        · subst hj; simp; ring
        · have hjv : j.val ≠ 0 := fun h => hj (Fin.ext h)
          simp [hj, hjv]
      simp_rw [this]; simp [Finset.sum_add_distrib]
      ring
    have hp0 : p 0 = u 0 := by
      have := hp_prefix 0
      convert this using 1
      rw [Finset.sum_eq_single (0 : Fin (K + 2))]
      · intro j hj hne
        have hj' : j.val ≤ 0 := (Finset.mem_filter.mp hj).2
        exact absurd (Fin.ext (Nat.eq_zero_of_le_zero hj')) hne
      · simp
    rw [hq_sum, hp_sum, hp0]
    field_simp [hu_pos.ne']
    ring
  -- Step B: For any `r : Fin (K + 1)`, partition the event by the last crossing `r`.
  let countLe : Fin (K + 1) → (Fin m → Fin (K + 2)) → ℕ := fun r c =>
    (Finset.univ.filter (fun k : Fin m => (c k).val ≤ r.val)).card
  let bad : Finset (Fin m → Fin (K + 2)) :=
    Finset.univ.filter (fun c => ∃ r : Fin (K + 1), m - K + r.val ≤ countLe r c)
  let A : Fin (K + 1) → Finset (Fin m → Fin (K + 2)) := fun r =>
    Finset.univ.filter (fun c =>
      m - K + r.val ≤ countLe r c ∧ ∀ s : Fin (K + 1), r < s → countLe s c < m - K + s.val)
  have hbad_sub : bad ⊆ Finset.univ.biUnion A := by
    intro c hc
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    let S : Finset (Fin (K + 1)) := Finset.univ.filter (fun r => m - K + r.val ≤ countLe r c)
    have hS : S.Nonempty := by
      obtain ⟨r, hr⟩ := hc
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
    let rmax := S.max' hS
    refine Finset.mem_biUnion.mpr ⟨rmax, Finset.mem_univ _, ?_⟩
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨(Finset.mem_filter.mp (Finset.max'_mem S hS)).2, ?_⟩
    intro s hs
    by_contra hge
    have hsS : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge⟩
    exact absurd (Finset.le_max' S s hsS) (not_le.mpr hs)
  have hA_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (K + 1))) A := by
    intro r _ s _ hrs
    change Disjoint (A r) (A s)
    rw [Finset.disjoint_left]
    intro c hcr hcs
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hcr hcs
    rcases lt_or_gt_of_ne hrs with h | h
    · exact absurd hcs.1 (not_le.mpr (hcr.2 s h))
    · exact absurd hcr.1 (not_le.mpr (hcs.2 r h))
  -- Step C: Exact fiberwise identity `∑_{c ∈ A r} M 0 c * w c = ∑_{c ∈ A r} M r c * w c`.
  have hfiber : ∀ r : Fin (K + 1),
      ∑ c ∈ A r, M 0 c * w c = ∑ c ∈ A r, M r c * w c := by
    intro r
    -- Project `c` to `proj r c k = if (c k).val ≤ r.val then none else some (c k)`.
    let proj : (Fin m → Fin (K + 2)) → (Fin m → Option (Fin (K + 2))) := fun c k =>
      if (c k).val ≤ r.val then none else some (c k)
    have hA_inv : ∀ c₁ c₂, proj c₁ = proj c₂ → (c₁ ∈ A r ↔ c₂ ∈ A r) := by
      intro c₁ c₂ heq
      have hcnt : ∀ s : Fin (K + 1), r ≤ s → countLe s c₁ = countLe s c₂ := by
        intro s hrs
        simp only [countLe]
        congr 1; ext k
        have hk := congr_fun heq k
        simp only [proj] at hk
        by_cases h1 : (c₁ k).val ≤ r.val <;> by_cases h2 : (c₂ k).val ≤ r.val
        · simp [le_trans h1 hrs, le_trans h2 hrs]
        · simp [h1, h2] at hk
        · simp [h1, h2] at hk
        · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at hk
          simp [hk]
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, hcnt r le_rfl]
      constructor <;> intro ⟨h1, h2⟩ <;> refine ⟨h1, fun s hs => ?_⟩
      · rw [← hcnt s hs.le]; exact h2 s hs
      · rw [hcnt s hs.le]; exact h2 s hs
    have hMr_inv : ∀ c₁ c₂, proj c₁ = proj c₂ → M r c₁ = M r c₂ := by
      intro c₁ c₂ heq
      simp only [M]
      congr 2; ext k
      have hk := congr_fun heq k
      simp only [proj] at hk
      by_cases h1 : (c₁ k).val ≤ r.val <;> by_cases h2 : (c₂ k).val ≤ r.val
      · simp [h1, h2]
      · simp [h1, h2] at hk
      · simp [h1, h2] at hk
      · simp [h1, h2]
    rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (t := (A r).image proj)
          (fun c hc => Finset.mem_image_of_mem _ hc),
        ← Finset.sum_fiberwise_of_maps_to (g := proj) (t := (A r).image proj)
          (fun c hc => Finset.mem_image_of_mem _ hc)]
    refine Finset.sum_congr rfl (fun π hπ => ?_)
    obtain ⟨c0, hc0_mem, hc0_eq⟩ := Finset.mem_image.mp hπ
    -- Rewrite the fiber as all `c : Fin m → Fin (K + 2)` with `proj c = π`.
    have hfib_eq : (A r).filter (fun c => proj c = π) =
        Finset.univ.filter (fun c => proj c = π) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨(hA_inv c0 c (hc0_eq.trans h.symm)).mp hc0_mem, h⟩⟩
    rw [hfib_eq]
    -- Factor each side as a product over `k : Fin m` of a sum over `j : Fin (K + 2)`.
    let fL : Fin m → Fin (K + 2) → ℝ := fun k j =>
      if (if j.val ≤ r.val then none else some j) = π k then
        (if j.val = 0 then 1 + l / u 0 else 1) * p j
      else 0
    let fR : Fin m → Fin (K + 2) → ℝ := fun k j =>
      if (if j.val ≤ r.val then none else some j) = π k then p j else 0
    have hLHS : ∑ c ∈ Finset.univ.filter (fun c => proj c = π), M 0 c * w c =
        ∏ k : Fin m, ∑ j : Fin (K + 2), fL k j := by
      rw [Fintype.prod_sum]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      by_cases hc : proj c = π
      · simp only [hc, ↓reduceIte, M, w]
        have hcard : (1 + l / u 0) ^ (Finset.univ.filter (fun k : Fin m => (c k).val ≤ (0 : Fin (K + 1)).val)).card =
            ∏ k : Fin m, (if (c k).val = 0 then 1 + l / u 0 else 1) := by
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
          congr 2; ext k; simp
        rw [hcard, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl (fun k _ => ?_)
        have hk : (if (c k).val ≤ r.val then none else some (c k)) = π k := congr_fun hc k
        simp [fL, hk]
      · rw [if_neg hc]
        have hex : ∃ k, ¬ ((if (c k).val ≤ r.val then none else some (c k)) = π k) := by
          by_contra hall; push Not at hall; exact hc (funext hall)
        obtain ⟨k, hk⟩ := hex
        exact (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [fL, hk])).symm
    have hRHS : ∑ c ∈ Finset.univ.filter (fun c => proj c = π), M r c * w c =
        (∏ k : Fin m, if π k = none then 1 + l / u r else 1) *
          ∏ k : Fin m, ∑ j : Fin (K + 2), fR k j := by
      have hconst : ∀ c ∈ Finset.univ.filter (fun c => proj c = π),
          M r c = ∏ k : Fin m, if π k = none then 1 + l / u r else 1 := by
        intro c hc
        have hcp : proj c = π := (Finset.mem_filter.mp hc).2
        simp only [M]
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        congr 2; ext k
        have hk := congr_fun hcp k
        simp only [proj] at hk
        by_cases hkr : (c k).val ≤ r.val
        · simp [hkr, ← hk]
        · simp [hkr, ← hk]
      rw [Finset.sum_congr rfl (fun c hc => by rw [hconst c hc])]
      rw [← Finset.mul_sum]
      congr 1
      rw [Fintype.prod_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      by_cases hc : proj c = π
      · simp only [hc, ↓reduceIte, w]
        refine Finset.prod_congr rfl (fun k _ => ?_)
        have hk : (if (c k).val ≤ r.val then none else some (c k)) = π k := congr_fun hc k
        simp [fR, hk]
      · rw [if_neg hc]
        have hex : ∃ k, ¬ ((if (c k).val ≤ r.val then none else some (c k)) = π k) := by
          by_contra hall; push Not at hall; exact hc (funext hall)
        obtain ⟨k, hk⟩ := hex
        exact (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [fR, hk])).symm
    rw [hLHS, hRHS, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun k _ => ?_)
    cases hπk : π k with
    | none =>
      simp only [↓reduceIte, fL, fR]
      have hL1 : ∑ j : Fin (K + 2),
          (if (if j.val ≤ r.val then (none : Option (Fin (K + 2))) else some j) = none then
            (if j.val = 0 then 1 + l / u 0 else 1) * p j else 0) =
          l + u r := by
        have hrew : ∀ j : Fin (K + 2),
            (if (if j.val ≤ r.val then none else some j) = none then
              (if j.val = 0 then 1 + l / u 0 else 1) * p j else 0) =
            (if j.val ≤ r.val then p j else 0) + (if j = 0 then (l / u 0) * p 0 else 0) := by
          intro j
          by_cases hj0 : j = 0
          · subst hj0; simp; ring
          · have hjv : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
            by_cases hjr : j.val ≤ r.val
            · simp [hj0, hjr]
            · simp [hj0, hjr]
        simp_rw [hrew]; rw [Finset.sum_add_distrib, ← Finset.sum_filter, hp_prefix r]; simp
        have hp0 : p 0 = u 0 := by
          have := hp_prefix 0
          convert this using 1
          rw [Finset.sum_eq_single (0 : Fin (K + 2))]
          · intro j hj hne
            have hj' : j.val ≤ 0 := (Finset.mem_filter.mp hj).2
            exact absurd (Fin.ext (Nat.eq_zero_of_le_zero hj')) hne
          · simp
        rw [hp0]
        field_simp [hu_pos.ne']
        ring
      have hR1 : ∑ j : Fin (K + 2),
          (if (if j.val ≤ r.val then none else some j) = none then p j else 0) = u r := by
        have hrew : ∀ j : Fin (K + 2),
            (if (if j.val ≤ r.val then none else some j) = none then p j else 0) =
            (if j.val ≤ r.val then p j else 0) := by
          intro j; by_cases hjr : j.val ≤ r.val <;> simp [hjr]
        simp_rw [hrew, ← Finset.sum_filter, hp_prefix r]
      rw [hπk]
      change (∑ j : Fin (K + 2), if (if j.val ≤ r.val then (none : Option (Fin (K + 2))) else some j) = none then
          (if j.val = 0 then 1 + l / u 0 else 1) * p j else 0) =
        (1 + l / u r) * ∑ j : Fin (K + 2), if (if j.val ≤ r.val then (none : Option (Fin (K + 2))) else some j) = none then p j else 0
      rw [hL1, hR1]
      have hur : 0 < u r := lt_of_lt_of_le hu_pos (hu_mono (Fin.zero_le r))
      field_simp [hur.ne']
      ring
    | some j0 =>
      simp only [reduceCtorEq, ↓reduceIte, one_mul, fL, fR]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases hjr : j.val ≤ r.val
      · simp [hjr, hπk]
      · simp only [hjr, ↓reduceIte, hπk, Option.some.injEq]
        by_cases hj : j = j0
        · subst hj
          have hjv : j.val ≠ 0 := by omega
          simp [hjv]
        · simp [hj]
  -- Combine Steps A, B, C.
  have hmain : δstar * ∑ c ∈ bad, w c ≤ (1 + l) ^ m := by
    calc δstar * ∑ c ∈ bad, w c
        ≤ δstar * ∑ c ∈ Finset.univ.biUnion A, w c :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hbad_sub (fun c _ _ => hw_nonneg c)) hδ_pos.le
      _ = ∑ r : Fin (K + 1), δstar * ∑ c ∈ A r, w c := by
          rw [Finset.sum_biUnion hA_disj, Finset.mul_sum]
      _ ≤ ∑ r : Fin (K + 1), ∑ c ∈ A r, M r c * w c := by
          refine Finset.sum_le_sum (fun r _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum (fun c hc => ?_)
          have hrc : m - K + r.val ≤ countLe r c := (Finset.mem_filter.mp hc).2.1
          have hbase : 1 ≤ 1 + l / u r := by
            have hur : 0 < u r := lt_of_lt_of_le hu_pos (hu_mono (Fin.zero_le r))
            linarith [div_pos hl hur]
          have hMge : δstar ≤ M r c :=
            le_trans (hδ_le r) (pow_le_pow_right₀ hbase hrc)
          exact mul_le_mul_of_nonneg_right hMge (hw_nonneg c)
      _ = ∑ r : Fin (K + 1), ∑ c ∈ A r, M 0 c * w c := by
          refine Finset.sum_congr rfl (fun r _ => (hfiber r).symm)
      _ = ∑ c ∈ Finset.univ.biUnion A, M 0 c * w c := (Finset.sum_biUnion hA_disj).symm
      _ ≤ ∑ c : Fin m → Fin (K + 2), M 0 c * w c :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun c _ _ => mul_nonneg (hM0_nonneg c) (hw_nonneg c))
      _ = (1 + l) ^ m := hsum_M0
  exact (le_div_iff₀ hδ_pos).mpr (by linarith)

/-! ### Part 3: Randomized probability integral transform for general CDFs -/

private noncomputable def cdfLe (ν : Measure ℝ) (x : ℝ) : ℝ := ν.real (Iic x)
private noncomputable def cdfLt (ν : Measure ℝ) (x : ℝ) : ℝ := ν.real (Iio x)

private lemma measurable_cdfLe (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Measurable (cdfLe ν) :=
  (show Monotone (cdfLe ν) from fun _ _ h =>
    measureReal_mono (Iic_subset_Iic.mpr h)).measurable

private lemma measurable_cdfLt (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Measurable (cdfLt ν) :=
  (show Monotone (cdfLt ν) from fun _ _ h =>
    measureReal_mono (Iio_subset_Iio h)).measurable

/-- The randomized reverse PIT `W(x, v) = 1 - (F(x-) + v (F(x) - F(x-)))` maps `ν × Unif[0, 1]`
to a law with `P(W ≤ t) = t` for all `t ∈ [0, 1]`. -/
private lemma pit_measure_Iic (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (ν.prod (volume.restrict (Icc (0 : ℝ) 1)))
      {p : ℝ × ℝ | 1 - (cdfLt ν p.1 + p.2 * (cdfLe ν p.1 - cdfLt ν p.1)) ≤ t} =
      ENNReal.ofReal t := by
  let μU : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure μU := by
    constructor
    simp [μU, Real.volume_Icc]
  let E : Set (ℝ × ℝ) := {p | 1 - (cdfLt ν p.1 + p.2 * (cdfLe ν p.1 - cdfLt ν p.1)) ≤ t}
  have hE_meas : MeasurableSet E := by
    refine measurableSet_le ?_ measurable_const
    exact measurable_const.sub (((measurable_cdfLt ν).comp measurable_fst).add
      (measurable_snd.mul (((measurable_cdfLe ν).comp measurable_fst).sub
        ((measurable_cdfLt ν).comp measurable_fst))))
  have hprod : (ν.prod μU) E = ∫⁻ x, μU (Prod.mk x ⁻¹' E) ∂ν :=
    Measure.prod_apply hE_meas
  rw [hprod]
  let s : ℝ := 1 - t
  have hs0 : 0 ≤ s := by linarith
  have hs1 : s ≤ 1 := by linarith
  -- Evaluate the inner fiber measure explicitly for every `x : ℝ`.
  have hinner : ∀ x : ℝ, μU (Prod.mk x ⁻¹' E) =
      if cdfLe ν x < s then 0
      else if s ≤ cdfLt ν x then 1
      else ENNReal.ofReal ((cdfLe ν x - s) / (cdfLe ν x - cdfLt ν x)) := by
    intro x
    have hle_lt : cdfLt ν x ≤ cdfLe ν x := measureReal_mono Iio_subset_Iic_self
    have hset : Prod.mk x ⁻¹' E =
        {v : ℝ | s ≤ cdfLt ν x + v * (cdfLe ν x - cdfLt ν x)} := by
      ext v; simp only [Set.mem_preimage, Set.mem_ofPred_eq, E, s]; constructor <;> intro h <;> linarith
    rw [hset]
    by_cases h1 : cdfLe ν x < s
    · rw [if_pos h1]
      have hm_v : MeasurableSet {v : ℝ | s ≤ cdfLt ν x + v * (cdfLe ν x - cdfLt ν x)} :=
        measurableSet_le measurable_const (measurable_const.add (measurable_id.mul measurable_const))
      have hdisj : μU ({v | s ≤ cdfLt ν x + v * (cdfLe ν x - cdfLt ν x)}) =
          volume ({v | s ≤ cdfLt ν x + v * (cdfLe ν x - cdfLt ν x)} ∩ Icc 0 1) :=
        Measure.restrict_apply hm_v
      rw [hdisj]
      have hempty : {v : ℝ | s ≤ cdfLt ν x + v * (cdfLe ν x - cdfLt ν x)} ∩ Icc 0 1 = ∅ := by
        ext v; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hv, _, hv1⟩
        have : v * (cdfLe ν x - cdfLt ν x) ≤ 1 * (cdfLe ν x - cdfLt ν x) :=
          mul_le_mul_of_nonneg_right hv1 (by linarith)
        linarith
      rw [hempty, measure_empty]
    · rw [if_neg h1]
      by_cases h2 : s ≤ cdfLt ν x
      · rw [if_pos h2]
        have hsub : Icc (0 : ℝ) 1 ⊆ {v | s ≤ cdfLt ν x + v * (cdfLe ν x - cdfLt ν x)} := by
          intro v hv; change s ≤ cdfLt ν x + v * (cdfLe ν x - cdfLt ν x)
          nlinarith [hv.1, mul_nonneg hv.1 (sub_nonneg.mpr hle_lt)]
        have hm_v : MeasurableSet {v : ℝ | s ≤ cdfLt ν x + v * (cdfLe ν x - cdfLt ν x)} :=
          measurableSet_le measurable_const (measurable_const.add (measurable_id.mul measurable_const))
        have : μU {v | s ≤ cdfLt ν x + v * (cdfLe ν x - cdfLt ν x)} = 1 := by
          rw [Measure.restrict_apply hm_v, inter_eq_right.mpr hsub, Real.volume_Icc]
          simp
        exact this
      · rw [if_neg h2]
        have hgap : 0 < cdfLe ν x - cdfLt ν x := by linarith
        let c : ℝ := (s - cdfLt ν x) / (cdfLe ν x - cdfLt ν x)
        have hc0 : 0 ≤ c := div_nonneg (by linarith) hgap.le
        have hc1 : c ≤ 1 := (div_le_one hgap).mpr (by linarith)
        have hinter : {v : ℝ | s ≤ cdfLt ν x + v * (cdfLe ν x - cdfLt ν x)} ∩ Icc 0 1 = Icc c 1 := by
          ext v
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, c]
          constructor
          · rintro ⟨hv, _, hv1⟩; exact ⟨(div_le_iff₀ hgap).mpr (by linarith), hv1⟩
          · rintro ⟨hv, hv1⟩
            have := (div_le_iff₀ hgap).mp hv
            exact ⟨by linarith, le_trans hc0 hv, hv1⟩
        have hm_v : MeasurableSet {v : ℝ | s ≤ cdfLt ν x + v * (cdfLe ν x - cdfLt ν x)} :=
          measurableSet_le measurable_const (measurable_const.add (measurable_id.mul measurable_const))
        rw [Measure.restrict_apply hm_v]
        rw [hinter, Real.volume_Icc]
        congr 1
        simp only [c]
        field_simp [hgap.ne']
        ring
  simp_rw [hinner]
  -- Case split on `s = 0` and `s = 1`.
  rcases eq_or_lt_of_le hs0 with hs_zero | hs_pos
  · have ht_eq : t = 1 := by linarith
    subst ht_eq
    have : ∀ x : ℝ, (if cdfLe ν x < s then (0 : ℝ≥0∞)
        else if s ≤ cdfLt ν x then 1
        else ENNReal.ofReal ((cdfLe ν x - s) / (cdfLe ν x - cdfLt ν x))) = 1 := by
      intro x
      have h0 : 0 ≤ cdfLt ν x := measureReal_nonneg
      have h1 : 0 ≤ cdfLe ν x := measureReal_nonneg
      rw [← hs_zero, if_neg (not_lt.mpr h1), if_pos h0]
    simp_rw [this]
    simp
  rcases eq_or_lt_of_le hs1 with hs_one | hs_lt1
  · have ht_eq : t = 0 := by linarith
    subst ht_eq
    have hzero : ∀ x : ℝ, (if cdfLe ν x < s then (0 : ℝ≥0∞)
        else if s ≤ cdfLt ν x then 1
        else ENNReal.ofReal ((cdfLe ν x - s) / (cdfLe ν x - cdfLt ν x))) =
        (if cdfLe ν x = 1 ∧ cdfLt ν x = 1 then 1 else 0) := by
      intro x
      have hle1 : cdfLe ν x ≤ 1 := by
        simpa [cdfLe] using measureReal_mono (μ := ν) (subset_univ (Iic x))
      have hlt1 : cdfLt ν x ≤ 1 := by
        simpa [cdfLt] using measureReal_mono (μ := ν) (subset_univ (Iio x))
      rw [hs_one]
      by_cases hA : cdfLe ν x < 1
      · rw [if_pos hA, if_neg (fun h => hA.ne h.1)]
      · have hAeq : cdfLe ν x = 1 := le_antisymm hle1 (not_lt.mp hA)
        rw [if_neg hA]
        by_cases hB : 1 ≤ cdfLt ν x
        · have hBeq : cdfLt ν x = 1 := le_antisymm hlt1 hB
          rw [if_pos hB, if_pos ⟨hAeq, hBeq⟩]
        · rw [if_neg hB, if_neg (fun h => hB (ge_of_eq h.2))]
          simp [hAeq]
    simp_rw [hzero]
    -- Show `ν {x | cdfLt ν x = 1} = 0`.
    have hnull : ν {x | cdfLe ν x = 1 ∧ cdfLt ν x = 1} = 0 := by
      have hsub : {x | cdfLe ν x = 1 ∧ cdfLt ν x = 1} ⊆ {x | cdfLt ν x = 1} := fun _ h => h.2
      refine measure_mono_null hsub ?_
      by_contra hne
      have hne_set : {x : ℝ | cdfLt ν x = 1}.Nonempty := nonempty_of_measure_ne_zero hne
      let B : Set ℝ := {x : ℝ | cdfLt ν x = 1}
      have hB_bdd : BddBelow B := by
        have hlt_ev : ∀ᶠ n : ℕ in atTop, ν (Iio (-(n : ℝ))) < 1 := by
          have htend : Tendsto (fun n : ℕ => ν (Iio (-(n : ℝ)))) atTop (𝓝 0) := by
            have := tendsto_measure_iInter_atTop (μ := ν) (s := fun n : ℕ => Iio (-(n : ℝ)))
              (fun _ => measurableSet_Iio.nullMeasurableSet)
              (fun i j hij x hx => lt_of_lt_of_le (mem_Iio.mp hx) (neg_le_neg (Nat.cast_le (α := ℝ).mpr hij)))
              ⟨0, measure_ne_top ν _⟩
            have hempty : (⋂ n : ℕ, Iio (-(n : ℝ))) = ∅ := by
              ext x; simp only [Set.mem_iInter, Set.mem_Iio, Set.mem_empty_iff_false, iff_false]
              intro h; obtain ⟨n, hn⟩ := exists_nat_gt (-x); linarith [h n]
            change Tendsto (fun n : ℕ => ν (Iio (-(n : ℝ)))) atTop (𝓝 (ν (⋂ n : ℕ, Iio (-(n : ℝ))))) at this
            simpa [hempty] using this
          exact htend.eventually (gt_mem_nhds one_pos)
        obtain ⟨N, hN⟩ := hlt_ev.exists
        refine ⟨-(N : ℝ), fun x hx => ?_⟩
        by_contra hlt
        have hmono : ν (Iio x) ≤ ν (Iio (-(N : ℝ))) := measure_mono (Iio_subset_Iio (not_le.mp hlt).le)
        have hxeq : ν (Iio x) = 1 := (ENNReal.toReal_eq_one_iff _).mp hx
        exact absurd (lt_of_le_of_lt (hxeq ▸ hmono) hN) (lt_irrefl 1)
      let x₀ : ℝ := sInf B
      have hB_sub : B ⊆ Ici x₀ := fun x hx => csInf_le hB_bdd hx
      have hIic : ν (Iic x₀) = 1 := by
        have hseq : ∀ n : ℕ, ∃ y ∈ B, y < x₀ + 1 / (n + 1 : ℝ) := fun n =>
          Real.lt_sInf_add_pos hne_set (by positivity)
        have hle : ∀ n : ℕ, 1 ≤ ν (Iio (x₀ + 1 / (n + 1 : ℝ))) := by
          intro n; obtain ⟨y, hyB, hylt⟩ := hseq n
          have : ν (Iio y) = 1 := by
            exact (ENNReal.toReal_eq_one_iff _).mp hyB
          exact this ▸ measure_mono (Iio_subset_Iio hylt.le)
        have hInter : (⋂ n : ℕ, Iio (x₀ + 1 / (n + 1 : ℝ))) = Iic x₀ := by
          ext x; simp only [Set.mem_iInter, Set.mem_Iio, Set.mem_Iic]
          constructor
          · intro h; by_contra hgt
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (not_le.mp hgt))
            linarith [h n]
          · intro h n; linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
        have hIic : ν (Iic x₀) = 1 := by
          have htend := tendsto_measure_iInter_atTop (μ := ν) (s := fun n : ℕ => Iio (x₀ + 1 / (n + 1 : ℝ)))
            (fun _ => measurableSet_Iio.nullMeasurableSet)
            (fun i j hij x hx => by
              have h1 : (1 : ℝ) / (j + 1 : ℝ) ≤ 1 / (i + 1 : ℝ) :=
                one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
              exact mem_Iio.mpr (by linarith [mem_Iio.mp hx]))
            ⟨0, measure_ne_top ν _⟩
          rw [hInter] at htend
          exact le_antisymm (by simpa [measure_univ] using measure_mono (μ := ν) (subset_univ (Iic x₀)))
            (ge_of_tendsto htend (Eventually.of_forall hle))
        exact hIic
      -- Actually `B ⊆ Ici x₀` and `ν (Iic x₀) = 1` implies `B ∩ Iic x₀ ⊆ {x₀}` and `ν {x₀} = 0`!
      have hB_eq : ν B = ν (B ∩ Iic x₀) := by
        have hcomp : ν (Iic x₀)ᶜ = 0 := by
          rw [measure_compl measurableSet_Iic (measure_ne_top ν _), hIic, measure_univ, tsub_self]
        rw [← measure_inter_add_sdiff B measurableSet_Iic,
            measure_mono_null (Set.sdiff_subset_compl B (Iic x₀)) hcomp, add_zero]
      have hsub_sing : B ∩ Iic x₀ ⊆ {x₀} := fun x ⟨hxB, hxle⟩ =>
        le_antisymm hxle (csInf_le hB_bdd hxB)
      have hsing0 : ν {x₀} = 0 := by
        by_cases hx0B : x₀ ∈ B
        · have hx0lt : ν (Iio x₀) = 1 := (ENNReal.toReal_eq_one_iff _).mp hx0B
          have : ν (Iio x₀) + ν {x₀} = ν (Iic x₀) := by
            rw [← measure_union (Set.disjoint_left.mpr fun _ h1 h2 => h1.ne h2) (measurableSet_singleton x₀)]
            congr 1; ext y; simp [le_iff_lt_or_eq]
          rw [hx0lt, hIic] at this
          have := congr_arg ENNReal.toReal this
          simp only [ENNReal.toReal_add ENNReal.one_ne_top (measure_ne_top ν _), ENNReal.toReal_one] at this
          have hz : (ν {x₀}).toReal = 0 := by linarith
          exact (ENNReal.toReal_eq_zero_iff _).mp hz |>.resolve_right (measure_ne_top ν _)
        · have : B ∩ Iic x₀ = ∅ := by
            ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
            rintro ⟨hxB, hxle⟩
            exact hx0B (le_antisymm hxle (csInf_le hB_bdd hxB) ▸ hxB)
          rw [this, measure_empty] at hB_eq; exact (hne hB_eq).elim
      have h0 : ν (B ∩ Iic x₀) = 0 := measure_mono_null hsub_sing hsing0
      rw [hB_eq, h0] at hne; exact (hne rfl).elim
    have hl : ∫⁻ x, (if cdfLe ν x = 1 ∧ cdfLt ν x = 1 then (1 : ℝ≥0∞) else 0) ∂ν =
        ν {x | cdfLe ν x = 1 ∧ cdfLt ν x = 1} := by
      have hm : MeasurableSet {x | cdfLe ν x = 1 ∧ cdfLt ν x = 1} :=
        (measurableSet_eq_fun (measurable_cdfLe ν) measurable_const).inter
          (measurableSet_eq_fun (measurable_cdfLt ν) measurable_const)
      simpa [Set.indicator] using lintegral_indicator_one hm
    rw [hl, hnull, ENNReal.ofReal_zero]
  -- Main case: `0 < s < 1`.
  let S : Set ℝ := {x : ℝ | cdfLe ν x < s}
  have hS_ne : S.Nonempty := by
    have htend : Tendsto (fun n : ℕ => ν (Iic (-(n : ℝ)))) atTop (𝓝 0) := by
      have := tendsto_measure_iInter_atTop (μ := ν) (s := fun n : ℕ => Iic (-(n : ℝ)))
        (fun _ => measurableSet_Iic.nullMeasurableSet)
        (fun i j hij x hx => le_trans (mem_Iic.mp hx) (neg_le_neg (Nat.cast_le (α := ℝ).mpr hij)))
        ⟨0, measure_ne_top ν _⟩
      have hempty : (⋂ n : ℕ, Iic (-(n : ℝ))) = ∅ := by
        ext x; simp only [Set.mem_iInter, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
        push Not; obtain ⟨n, hn⟩ := exists_nat_gt (-x); exact ⟨n, by linarith⟩
      change Tendsto (fun n : ℕ => ν (Iic (-(n : ℝ)))) atTop (𝓝 (ν (⋂ n : ℕ, Iic (-(n : ℝ))))) at this
      simpa [hempty] using this
    obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hs_pos))).exists
    refine ⟨-(N : ℝ), ?_⟩
    simp only [S, Set.mem_ofPred_eq, cdfLe, Measure.real]
    rw [← ENNReal.toReal_ofReal hs_pos.le]
    exact (ENNReal.toReal_lt_toReal (measure_ne_top ν _) ENNReal.ofReal_ne_top).mpr hN
  have hS_bdd : BddAbove S := by
    have htend : Tendsto (fun n : ℕ => ν (Iic (n : ℝ))) atTop (𝓝 1) := by
      have := tendsto_measure_iUnion_atTop (μ := ν) (s := fun n : ℕ => Iic (n : ℝ))
        (fun i j hij x hx => le_trans (mem_Iic.mp hx) (Nat.cast_le (α := ℝ).mpr hij))
      have huniv : (⋃ n : ℕ, Iic (n : ℝ)) = Set.univ := by
        ext x; simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
        exact exists_nat_ge x
      change Tendsto (fun n : ℕ => ν (Iic (n : ℝ))) atTop (𝓝 (ν (⋃ n : ℕ, Iic (n : ℝ)))) at this
      simpa [huniv] using this
    have hs_lt_one : ENNReal.ofReal s < 1 := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_lt_ofReal_iff one_pos |>.mpr hs_lt1
    obtain ⟨N, hN⟩ := (htend.eventually (lt_mem_nhds hs_lt_one)).exists
    refine ⟨(N : ℝ), fun x hx => ?_⟩
    by_contra hgt
    have hle : ν (Iic (N : ℝ)) ≤ ν (Iic x) := measure_mono (Iic_subset_Iic.mpr (not_le.mp hgt).le)
    have hlt : cdfLe ν x < s := hx
    have h1 : ν (Iic x) < ENNReal.ofReal s := by
      rw [show ν (Iic x) = ENNReal.ofReal (cdfLe ν x) by
        simp [cdfLe, Measure.real, ENNReal.ofReal_toReal (measure_ne_top ν _)]]
      exact (ENNReal.ofReal_lt_ofReal_iff hs_pos).mpr hlt
    exact absurd (lt_of_le_of_lt hle h1) (not_lt.mpr hN.le)
  let x₀ : ℝ := sSup S
  -- Show `cdfLt ν x₀ ≤ s ≤ cdfLe ν x₀`.
  have hx₀_ge : s ≤ cdfLe ν x₀ := by
    have htend : Tendsto (fun n : ℕ => ν (Iic (x₀ + 1 / (n + 1 : ℝ)))) atTop (𝓝 (ν (Iic x₀))) := by
      have := tendsto_measure_iInter_atTop (μ := ν)
        (s := fun n : ℕ => Iic (x₀ + 1 / (n + 1 : ℝ)))
        (fun _ => measurableSet_Iic.nullMeasurableSet)
        (fun i j hij x hx => by
          have h1 : (1 : ℝ) / (j + 1 : ℝ) ≤ 1 / (i + 1 : ℝ) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
          exact mem_Iic.mpr (by linarith [mem_Iic.mp hx, h1]))
        ⟨0, measure_ne_top ν _⟩
      have hInter : (⋂ n : ℕ, Iic (x₀ + 1 / (n + 1 : ℝ))) = Iic x₀ := by
        ext x; simp only [Set.mem_iInter, Set.mem_Iic]
        constructor
        · intro h; by_contra hgt
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (not_le.mp hgt))
          linarith [h n]
        · intro h n; linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
      change Tendsto (fun n : ℕ => ν (Iic (x₀ + 1 / (n + 1 : ℝ)))) atTop (𝓝 (ν (⋂ n : ℕ, Iic (x₀ + 1 / (n + 1 : ℝ))))) at this
      rwa [hInter] at this
    have hge : ∀ n : ℕ, ENNReal.ofReal s ≤ ν (Iic (x₀ + 1 / (n + 1 : ℝ))) := by
      intro n
      have hposn : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      have hnS : x₀ + 1 / (n + 1 : ℝ) ∉ S := fun h =>
        not_le.mpr (by linarith : x₀ < x₀ + 1 / (n + 1 : ℝ)) (le_csSup hS_bdd h)
      have hsn : s ≤ cdfLe ν (x₀ + 1 / (n + 1 : ℝ)) := not_lt.mp hnS
      rw [show ν (Iic (x₀ + 1 / (n + 1 : ℝ))) = ENNReal.ofReal (cdfLe ν (x₀ + 1 / (n + 1 : ℝ))) by
        simp [cdfLe, Measure.real, ENNReal.ofReal_toReal (measure_ne_top ν _)]]
      exact ENNReal.ofReal_le_ofReal hsn
    have hle_enn : ENNReal.ofReal s ≤ ν (Iic x₀) := ge_of_tendsto htend (Eventually.of_forall hge)
    simpa [cdfLe, Measure.real, ENNReal.toReal_ofReal hs0] using
      ENNReal.toReal_mono (measure_ne_top ν _) hle_enn
  have hx₀_le : cdfLt ν x₀ ≤ s := by
    have htend : Tendsto (fun n : ℕ => ν (Iic (x₀ - 1 / (n + 1 : ℝ)))) atTop (𝓝 (ν (Iio x₀))) := by
      have := tendsto_measure_iUnion_atTop (μ := ν)
        (s := fun n : ℕ => Iic (x₀ - 1 / (n + 1 : ℝ)))
        (fun i j hij x hx => by
          have h1 : (1 : ℝ) / (j + 1 : ℝ) ≤ 1 / (i + 1 : ℝ) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
          have h2 : x ≤ x₀ - 1 / (i + 1 : ℝ) := mem_Iic.mp hx
          exact mem_Iic.mpr (by linarith))
      have hUnion : (⋃ n : ℕ, Iic (x₀ - 1 / (n + 1 : ℝ))) = Iio x₀ := by
        ext x; simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_Iio]
        constructor
        · rintro ⟨n, hn⟩; linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
        · intro hx; obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
          exact ⟨n, by linarith [hn]⟩
      change Tendsto (fun n : ℕ => ν (Iic (x₀ - 1 / (n + 1 : ℝ)))) atTop (𝓝 (ν (⋃ n : ℕ, Iic (x₀ - 1 / (n + 1 : ℝ))))) at this
      rwa [hUnion] at this
    have hle : ∀ n : ℕ, ν (Iic (x₀ - 1 / (n + 1 : ℝ))) ≤ ENNReal.ofReal s := by
      intro n
      have hposn : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      have hlt : x₀ - 1 / (n + 1 : ℝ) < x₀ := by linarith
      obtain ⟨y, hyS, hylt⟩ := exists_lt_of_lt_csSup hS_ne hlt
      have : ν (Iic y) ≤ ENNReal.ofReal s := by
        rw [show ν (Iic y) = ENNReal.ofReal (cdfLe ν y) by
          simp [cdfLe, Measure.real, ENNReal.ofReal_toReal (measure_ne_top ν _)]]
        exact ENNReal.ofReal_le_ofReal (le_of_lt hyS)
      exact le_trans (measure_mono (Iic_subset_Iic.mpr hylt.le)) this
    have hle_enn : ν (Iio x₀) ≤ ENNReal.ofReal s := le_of_tendsto htend (Eventually.of_forall hle)
    simpa [cdfLt, Measure.real, ENNReal.toReal_ofReal hs0] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
  -- Split the `lintegral` over `Iio x₀`, `{x₀}`, and `Ioi x₀`.
  let c₀ : ℝ≥0∞ :=
    if cdfLe ν x₀ < s then 0
    else if s ≤ cdfLt ν x₀ then 1
    else ENNReal.ofReal ((cdfLe ν x₀ - s) / (cdfLe ν x₀ - cdfLt ν x₀))
  have hfn_eq : (fun x : ℝ =>
      if cdfLe ν x < s then (0 : ℝ≥0∞)
      else if s ≤ cdfLt ν x then 1
      else ENNReal.ofReal ((cdfLe ν x - s) / (cdfLe ν x - cdfLt ν x))) =
      Set.indicator (Ioi x₀) (fun _ => (1 : ℝ≥0∞)) +
      Set.indicator ({x₀} : Set ℝ) (fun _ => c₀) := by
    ext x
    rcases lt_trichotomy x x₀ with hx | rfl | hx
    · obtain ⟨y, hyS, hylt⟩ := exists_lt_of_lt_csSup hS_ne hx
      have hxs : cdfLe ν x < s :=
        lt_of_le_of_lt (measureReal_mono (Iic_subset_Iic.mpr hylt.le)) hyS
      simp [hxs, not_lt.mpr hx.le, hx.ne]
    · simp [c₀]
    · have hxs_lt : s ≤ cdfLt ν x :=
        le_trans hx₀_ge (measureReal_mono (fun y hy => lt_of_le_of_lt hy hx))
      have hxs_le : ¬ cdfLe ν x < s :=
        not_lt.mpr (le_trans hxs_lt (measureReal_mono Iio_subset_Iic_self))
      simp [hxs_lt, hxs_le, hx, hx.ne']
  rw [hfn_eq]
  change ∫⁻ x, Set.indicator (Ioi x₀) (fun _ => (1 : ℝ≥0∞)) x +
      Set.indicator ({x₀} : Set ℝ) (fun _ => c₀) x ∂ν = _
  rw [lintegral_add_left (measurable_const.indicator measurableSet_Ioi),
      show Set.indicator (Ioi x₀) (fun _ => (1 : ℝ≥0∞)) = Set.indicator (Ioi x₀) (1 : ℝ → ℝ≥0∞) from rfl,
      lintegral_indicator_one measurableSet_Ioi,
      lintegral_indicator_const (measurableSet_singleton x₀)]
  have hIoi : ν (Ioi x₀) = ENNReal.ofReal (1 - cdfLe ν x₀) := by
    rw [show Ioi x₀ = (Iic x₀)ᶜ by ext y; simp,
        measure_compl measurableSet_Iic (measure_ne_top ν _), measure_univ]
    have h1 : ν (Iic x₀) = ENNReal.ofReal (cdfLe ν x₀) := by
      simp [cdfLe, Measure.real, ENNReal.ofReal_toReal (measure_ne_top ν _)]
    rw [h1, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (show 0 ≤ cdfLe ν x₀ from measureReal_nonneg)]
  have hsing : ν {x₀} = ENNReal.ofReal (cdfLe ν x₀ - cdfLt ν x₀) := by
    have hunion : ν (Iio x₀) + ν {x₀} = ν (Iic x₀) := by
      rw [← measure_union (Set.disjoint_left.mpr fun _ h1 h2 => h1.ne h2) (measurableSet_singleton x₀)]
      congr 1; ext y; simp [le_iff_lt_or_eq]
    have h1 : ν (Iic x₀) = ENNReal.ofReal (cdfLe ν x₀) := by
      simp [cdfLe, Measure.real, ENNReal.ofReal_toReal (measure_ne_top ν _)]
    have h2 : ν (Iio x₀) = ENNReal.ofReal (cdfLt ν x₀) := by
      simp [cdfLt, Measure.real, ENNReal.ofReal_toReal (measure_ne_top ν _)]
    have hsub : cdfLt ν x₀ ≤ cdfLe ν x₀ := measureReal_mono Iio_subset_Iic_self
    rw [h1, h2] at hunion
    have : ν {x₀} = ENNReal.ofReal (cdfLe ν x₀) - ENNReal.ofReal (cdfLt ν x₀) :=
      ENNReal.eq_sub_of_add_eq' ENNReal.ofReal_ne_top ((add_comm _ _).trans hunion)
    rw [this, ← ENNReal.ofReal_sub _ (show 0 ≤ cdfLt ν x₀ from measureReal_nonneg)]
  have hmid : c₀ * ν {x₀} = ENNReal.ofReal (cdfLe ν x₀ - s) := by
    simp only [c₀, if_neg (not_lt.mpr hx₀_ge)]
    by_cases heq : s ≤ cdfLt ν x₀
    · rw [if_pos heq, one_mul, hsing]
      congr 1
      linarith [le_antisymm hx₀_le heq]
    · rw [if_neg heq, hsing]
      have hgap : 0 < cdfLe ν x₀ - cdfLt ν x₀ := by linarith
      rw [← ENNReal.ofReal_mul (div_nonneg (by linarith) hgap.le)]
      congr 1
      field_simp [hgap.ne']
  rw [hIoi, hmid, ← ENNReal.ofReal_add (by
      have : cdfLe ν x₀ ≤ 1 := by simpa [cdfLe] using measureReal_mono (μ := ν) (subset_univ (Iic x₀))
      linarith) (by linarith)]
  congr 1
  simp only [s]; ring

/-! ### Part 4: One-sided DKW--Massart inequality (non-strict crossing bound) -/

/-- One-sided DKW--Massart inequality: for i.i.d. real random variables `X : Fin m → Ω → ℝ`
(`m ≥ 1`) with common CDF `F(x) = μ.real (X 0 ⁻¹' Iic x)` and any `0 < ε < 1`,
`P(∃ x : ℝ, ε ≤ F(x) - F_m(ω, x)) ≤ exp(-2 m ε²)`. -/
private lemma dkw_one_sided {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m : ℕ} [NeZero m] (hm : 0 < m) (X : Fin m → Ω → ℝ)
    (hmeas : ∀ i, Measurable (X i))
    (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    (μ {ω | ∃ x : ℝ, ε ≤ μ.real (X 0 ⁻¹' Iic x) -
        ((Finset.univ.filter (fun i : Fin m => X i ω ≤ x)).card : ℝ) / m}).toReal ≤
      Real.exp (-2 * (m : ℝ) * ε ^ 2) := by
  let ν : Measure ℝ := μ.map (X 0)
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (hmeas 0).aemeasurable
  have hcdf_eq : ∀ x : ℝ, μ.real (X 0 ⁻¹' Iic x) = cdfLe ν x := by
    intro x
    simp only [cdfLe, ν, Measure.real]
    rw [Measure.map_apply (hmeas 0) measurableSet_Iic]
  -- Move to the product space `(Fin m → ℝ)` with law `Measure.pi (fun _ => ν)`.
  have hmap_X : μ.map (fun ω i => X i ω) = Measure.pi (fun _ : Fin m => ν) := by
    rw [hindep.map_fun_eq_pi_map (fun i => (hmeas i).aemeasurable)]
    congr 1; funext i; exact (hident i).map_eq
  let badX : Set (Fin m → ℝ) := {y | ∃ x : ℝ, ε ≤ cdfLe ν x -
      ((Finset.univ.filter (fun i : Fin m => y i ≤ x)).card : ℝ) / m}
  have hbadX_meas : MeasurableSet badX := by
    have heq : badX = ⋃ q : ℚ, {y : Fin m → ℝ | ε ≤ cdfLe ν (q : ℝ) -
        ((Finset.univ.filter (fun i : Fin m => y i ≤ (q : ℝ))).card : ℝ) / m} := by
      ext y; constructor
      · rintro ⟨x, hx⟩
        let S := Finset.univ.filter (fun i : Fin m => x < y i)
        have hq : ∃ q : ℚ, x < (q : ℝ) ∧ ∀ i ∈ S, (q : ℝ) < y i := by
          by_cases hS : S.Nonempty
          · let y0 := S.inf' hS y
            have hx0 : x < y0 := by
              obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' hS y
              change x < S.inf' hS y; rw [heq]; exact (Finset.mem_filter.mp hi).2
            obtain ⟨q, h1, h2⟩ := exists_rat_btwn hx0
            exact ⟨q, h1, fun i hi => lt_of_lt_of_le h2 (Finset.inf'_le y hi)⟩
          · obtain ⟨q, hq⟩ := exists_rat_gt x
            exact ⟨q, hq, fun i hi => (hS ⟨i, hi⟩).elim⟩
        obtain ⟨q, hxq, hqy⟩ := hq
        refine Set.mem_iUnion.mpr ⟨q, ?_⟩
        have hF : cdfLe ν x ≤ cdfLe ν (q : ℝ) := measureReal_mono (Iic_subset_Iic.mpr hxq.le)
        have hfilt : Finset.univ.filter (fun i : Fin m => y i ≤ (q : ℝ)) =
            Finset.univ.filter (fun i : Fin m => y i ≤ x) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hle; by_contra hgt
            have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hgt⟩
            exact absurd (hqy i hiS) (not_lt.mpr hle)
          · intro hle; exact le_trans hle hxq.le
        change ε ≤ cdfLe ν (q : ℝ) - ((Finset.univ.filter (fun i : Fin m => y i ≤ (q : ℝ))).card : ℝ) / m
        rw [hfilt]; linarith
      · intro h; obtain ⟨q, hq⟩ := Set.mem_iUnion.mp h; exact ⟨(q : ℝ), hq⟩
    rw [heq]
    refine MeasurableSet.iUnion (fun q : ℚ => ?_)
    refine measurableSet_le measurable_const (measurable_const.sub ?_)
    have hsum_m : Measurable (fun y : Fin m → ℝ =>
        ∑ i : Fin m, Set.indicator (Iic (q : ℝ)) (fun _ => (1 : ℝ)) (y i)) :=
      Finset.measurable_sum _ (fun i _ =>
        (measurable_const.indicator measurableSet_Iic).comp (measurable_pi_apply i))
    exact (show (fun y : Fin m → ℝ => ((Finset.univ.filter (fun i : Fin m => y i ≤ (q : ℝ))).card : ℝ) / m) =
        (fun y => (∑ i : Fin m, Set.indicator (Iic (q : ℝ)) (fun _ => (1 : ℝ)) (y i)) / m) by
          funext y; simp [Set.indicator, Finset.sum_boole]) ▸ (hsum_m.div_const (m : ℝ))
  have hpre : {ω | ∃ x : ℝ, ε ≤ μ.real (X 0 ⁻¹' Iic x) -
      ((Finset.univ.filter (fun i : Fin m => X i ω ≤ x)).card : ℝ) / m} =
      (fun ω i => X i ω) ⁻¹' badX := by
    ext ω; simp [badX, hcdf_eq]
  -- Express `badX` as a countable/finite union? Actually `badX` is already measurable since
  -- the supremum of `F(x) - F_m(x)` is attained at `x = y i` or from the left `y i`!
  -- Even simpler: bound `μ (X ⁻¹' badX)` using `outerMeasure` monotonicity via `map` on a
  -- **measurable superset** `badPIT` in `(Fin m → ℝ × ℝ)`!
  let μU : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure μU := by
    constructor; simp [μU, Real.volume_Icc]
  let ρ : Measure (ℝ × ℝ) := ν.prod μU
  have : IsProbabilityMeasure ρ := inferInstance
  let P : Measure (Fin m → ℝ × ℝ) := Measure.pi (fun _ : Fin m => ρ)
  have : IsProbabilityMeasure P := inferInstance
  let W : ℝ × ℝ → ℝ := fun p => 1 - (cdfLt ν p.1 + p.2 * (cdfLe ν p.1 - cdfLt ν p.1))
  have hW_meas : Measurable W :=
    measurable_const.sub (((measurable_cdfLt ν).comp measurable_fst).add
      (measurable_snd.mul (((measurable_cdfLe ν).comp measurable_fst).sub
        ((measurable_cdfLt ν).comp measurable_fst))))
  -- Parameters `i* = ⌊m ε⌋ + 1`, `K = m - i*`, `u r = (i* + r) / m - ε`.
  let istar : ℕ := Nat.floor ((m : ℝ) * ε) + 1
  have histar_gt : (m : ℝ) * ε < (istar : ℝ) := by
    simp only [istar, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have histar_le : istar ≤ m := by
    have : (m : ℝ) * ε < (m : ℝ) := by
      have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm; nlinarith
    have := (Nat.floor_lt (by positivity)).mpr this
    omega
  let K : ℕ := m - istar
  have hmK : m - K = istar := by omega
  let u : Fin (K + 1) → ℝ := fun r => ((istar + r.val : ℕ) : ℝ) / m - ε
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hu_pos : 0 < u 0 := by
    simp only [u, Fin.val_zero, add_zero]
    exact sub_pos.mpr ((lt_div_iff₀ hm_pos).mpr (by linarith))
  have hu_mono : Monotone u := by
    intro r₁ r₂ h
    simp only [u]
    refine sub_le_sub_right ?_ ε
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_left h istar) hm_pos.le
  have hu_lt1 : u (Fin.last K) ≤ 1 := by
    simp only [u, Fin.val_last]
    rw [show istar + K = m by omega, div_self hm_pos.ne']
    linarith
  have hu_pos_all : ∀ r : Fin (K + 1), 0 < u r := fun r =>
    lt_of_lt_of_le hu_pos (hu_mono (Fin.zero_le r))
  -- Define buckets `bucket : ℝ → Fin (K + 2)`.
  let bucket : ℝ → Fin (K + 2) := fun t =>
    let S := Finset.univ.filter (fun r : Fin (K + 1) => t ≤ u r)
    if h : S.Nonempty then (S.min' h).castSucc else Fin.last (K + 1)
  have hbucket_le : ∀ (t : ℝ) (r : Fin (K + 1)), (bucket t).val ≤ r.val ↔ t ≤ u r := by
    intro t r
    simp only [bucket]
    by_cases hS : (Finset.univ.filter (fun r' : Fin (K + 1) => t ≤ u r')).Nonempty
    · rw [dif_pos hS, Fin.val_castSucc]
      constructor
      · intro hle
        exact le_trans (Finset.mem_filter.mp (Finset.min'_mem _ hS)).2 (hu_mono hle)
      · intro ht
        exact Finset.min'_le _ r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
    · rw [dif_neg hS, Fin.val_last]
      constructor
      · intro h; omega
      · intro ht; exact (hS ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩).elim
  have hbucket_meas : Measurable bucket := by
    apply measurable_to_countable'
    intro j
    by_cases hj : j.val ≤ K
    · let r : Fin (K + 1) := ⟨j.val, by omega⟩
      have hset : bucket ⁻¹' {j} =
          if h0 : j.val = 0 then Iic (u r)
          else Ioc (u ⟨j.val - 1, by omega⟩) (u r) := by
        ext t; simp only [Set.mem_preimage, Set.mem_singleton_iff]
        split_ifs with h0
        · rw [Set.mem_Iic, ← hbucket_le t r]
          simp only [r, h0]
          exact ⟨fun h => by rw [h]; simp [h0], fun h => Fin.ext (by rw [h0]; exact Nat.eq_zero_of_le_zero h)⟩
        · rw [Set.mem_Ioc, ← hbucket_le t r]
          have hprev : u ⟨j.val - 1, by omega⟩ < t ↔ j.val - 1 < (bucket t).val := by
            rw [← not_le, ← hbucket_le t ⟨j.val - 1, by omega⟩, not_le]
          rw [hprev]; simp only [r]
          constructor
          · intro h; rw [h]; omega
          · intro ⟨h1, h2⟩; exact Fin.ext (by omega)
      rw [hset]; split_ifs
      · exact measurableSet_Iic
      · exact measurableSet_Ioc
    · have hjlast : j = Fin.last (K + 1) := Fin.ext (by simp [Fin.val_last]; omega)
      have hset : bucket ⁻¹' {j} = Ioi (u (Fin.last K)) := by
        ext t; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioi, hjlast]
        rw [← not_le, ← hbucket_le t (Fin.last K)]
        simp only [Fin.val_last, not_le]
        exact ⟨fun h => by rw [h]; omega, fun h => Fin.ext (by omega)⟩
      rw [hset]; exact measurableSet_Ioi
  -- Bucket probabilities `p : Fin (K + 2) → ℝ`.
  let p : Fin (K + 2) → ℝ := fun j => ρ.real ((bucket ∘ W) ⁻¹' {j})
  have hp_nonneg : ∀ j, 0 ≤ p j := fun _ => measureReal_nonneg
  have hp_prefix : ∀ r : Fin (K + 1),
      ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 2) => j.val ≤ r.val), p j = u r := by
    intro r
    have hsum : ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 2) => j.val ≤ r.val), p j =
        ρ.real (⋃ j ∈ Finset.univ.filter (fun j : Fin (K + 2) => j.val ≤ r.val),
          (bucket ∘ W) ⁻¹' {j}) := by
      simp only [p, Measure.real]
      rw [measure_biUnion_finset]
      · exact (ENNReal.toReal_sum (fun j _ => measure_ne_top ρ _)).symm
      · intro j₁ _ j₂ _ hne
        exact Set.disjoint_left.mpr fun _ h1 h2 => hne (h1.symm.trans h2)
      · intro j _; exact (hbucket_meas.comp hW_meas) (measurableSet_singleton j)
    rw [hsum]
    have hset : (⋃ j ∈ Finset.univ.filter (fun j : Fin (K + 2) => j.val ≤ r.val),
        (bucket ∘ W) ⁻¹' {j}) = {q | W q ≤ u r} := by
      ext q; simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_preimage, Function.comp_apply, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨j, hjr, hbq⟩; rw [← hbucket_le]; rwa [hbq]
      · intro h; exact ⟨bucket (W q), (hbucket_le (W q) r).mpr h, rfl⟩
    rw [hset]
    have hur0 : 0 ≤ u r := (hu_pos_all r).le
    have hur1 : u r ≤ 1 := le_trans (hu_mono (Fin.le_last r)) hu_lt1
    have hpit := pit_measure_Iic ν hur0 hur1
    simp only [Measure.real, ρ, W] at hpit ⊢
    rw [hpit, ENNReal.toReal_ofReal hur0]
  have hp_sum : ∑ j : Fin (K + 2), p j = 1 := by
    simp only [p, Measure.real]
    rw [← ENNReal.toReal_sum (fun j _ => measure_ne_top ρ _),
        ← measure_biUnion_finset (fun j₁ _ j₂ _ hne =>
          Set.disjoint_left.mpr fun _ h1 h2 => hne (h1.symm.trans h2))
          (fun j _ => (hbucket_meas.comp hW_meas) (measurableSet_singleton j))]
    have : (⋃ j ∈ (Finset.univ : Finset (Fin (K + 2))), (bucket ∘ W) ⁻¹' {j}) = Set.univ := by
      ext q; simp
    rw [this, measure_univ, ENNReal.toReal_one]
  -- Event `E_bad` in `Fin m → ℝ × ℝ` and null set `E_zero = {∃ i, W (z i) ≤ 0}`.
  let E_bad : Set (Fin m → ℝ × ℝ) := {z |
    ∃ r : Fin (K + 1), istar + r.val ≤
      (Finset.univ.filter (fun i : Fin m => (bucket (W (z i))).val ≤ r.val)).card}
  let E_zero : Set (Fin m → ℝ × ℝ) := {z | ∃ i : Fin m, W (z i) ≤ 0}
  have hE_zero_null : P E_zero = 0 := by
    have : E_zero = ⋃ i : Fin m, (fun z : Fin m → ℝ × ℝ => z i) ⁻¹' {q | W q ≤ 0} := by
      ext z; simp [E_zero]
    rw [this]
    refine measure_iUnion_null (fun i => ?_)
    have hmap : P.map (fun z : Fin m → ℝ × ℝ => z i) = ρ := by
      change P.map (Function.eval i) = ρ
      rw [Measure.pi_map_eval]; simp [measure_univ]
    rw [← Measure.map_apply (measurable_pi_apply i) (measurableSet_le hW_meas measurable_const), hmap]
    simpa [ρ, W] using pit_measure_Iic ν le_rfl zero_le_one
  -- Show `badX ×ˢ univ ⊆ E_bad ∪ E_zero ∪ {∃ i, (z i).2 < 0}` (actually `{(z i).2 ∈ [0,1]}` holds a.e. under `P`).
  let E_unit : Set (Fin m → ℝ × ℝ) := {z | ∀ i : Fin m, (z i).2 ∈ Icc (0 : ℝ) 1}
  have hE_unit_compl : P E_unitᶜ = 0 := by
    have : E_unitᶜ = ⋃ i : Fin m, (fun z : Fin m → ℝ × ℝ => z i) ⁻¹' (Set.univ ×ˢ (Icc (0 : ℝ) 1)ᶜ) := by
      ext z; simp [E_unit]
    rw [this]
    refine measure_iUnion_null (fun i => ?_)
    have hmap : P.map (fun z : Fin m → ℝ × ℝ => z i) = ρ := by
      change P.map (Function.eval i) = ρ
      rw [Measure.pi_map_eval]; simp [measure_univ]
    rw [← Measure.map_apply (measurable_pi_apply i) (MeasurableSet.univ.prod measurableSet_Icc.compl), hmap]
    simp [ρ, Measure.prod_prod, μU, Measure.restrict_apply]
  have hsub_all : (fun z : Fin m → ℝ × ℝ => fun i => (z i).1) ⁻¹' badX ⊆
      E_bad ∪ E_zero ∪ E_unitᶜ := by
    intro z hz
    by_cases hu : z ∈ E_unit
    · obtain ⟨x, hx⟩ := hz
      let A_le := Finset.univ.filter (fun i : Fin m => (z i).1 ≤ x)
      let k := A_le.card
      have hk_le : k ≤ m := by
        calc k ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
          _ = m := by simp
      have hW_bound : ∀ i : Fin m, x < (z i).1 → W (z i) ≤ 1 - cdfLe ν x := by
        intro i hxi
        have hv0 : 0 ≤ (z i).2 := (hu i).1
        have hgap : 0 ≤ cdfLe ν (z i).1 - cdfLt ν (z i).1 :=
          sub_nonneg.mpr (measureReal_mono Iio_subset_Iic_self)
        have hmono : cdfLe ν x ≤ cdfLt ν (z i).1 :=
          measureReal_mono (fun y hy => lt_of_le_of_lt hy hxi)
        simp only [W]; nlinarith
      have hcard_gt : m - k = (Finset.univ.filter (fun i : Fin m => x < (z i).1)).card := by
        have hpart := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin m))) (p := fun i => (z i).1 ≤ x)
        simp only [Finset.card_univ, Fintype.card_fin, not_le] at hpart
        have hsum : A_le.card + (Finset.univ.filter (fun i : Fin m => x < (z i).1)).card = m := hpart
        change m - A_le.card = _; omega
      have h1F_le : 1 - cdfLe ν x ≤ ((m - k : ℕ) : ℝ) / m - ε := by
        have hcast : ((m - k : ℕ) : ℝ) / m = 1 - (k : ℝ) / m := by
          rw [Nat.cast_sub hk_le]; field_simp [hm_pos.ne']
        rw [hcast]; linarith
      have hmk_ge : (m : ℝ) * ε ≤ ((m - k : ℕ) : ℝ) := by
        have hF1 : cdfLe ν x ≤ 1 := by
          simpa [cdfLe] using measureReal_mono (μ := ν) (subset_univ (Iic x))
        have : 0 ≤ 1 - cdfLe ν x := by linarith
        have := le_trans this h1F_le
        have h1 : ε ≤ ((m - k : ℕ) : ℝ) / m := by linarith
        have h2 := (le_div_iff₀ hm_pos).mp h1
        linarith
      by_cases hmk_eq : ((m - k : ℕ) : ℝ) ≤ (m : ℝ) * ε
      · -- Then `1 - cdfLe ν x ≤ 0` and `m - k ≥ 1`, so some `W (z i) ≤ 0`!
        have hpos_mk : 0 < m - k := by
          by_contra hz0
          have : m - k = 0 := Nat.eq_zero_of_not_pos hz0
          simp [this] at hmk_ge; nlinarith
        have hne_gt : (Finset.univ.filter (fun i : Fin m => x < (z i).1)).Nonempty :=
          Finset.card_pos.mp (hcard_gt ▸ hpos_mk)
        obtain ⟨i, hi⟩ := hne_gt
        refine Or.inl (Or.inr ⟨i, le_trans (hW_bound i (Finset.mem_filter.mp hi).2) ?_⟩)
        have : ((m - k : ℕ) : ℝ) / m ≤ ε := (div_le_iff₀ hm_pos).mpr (by linarith)
        linarith
      · -- Then `m - k ≥ istar` and `m - k ≤ m`.
        have hmk_istar : istar ≤ m - k := by
          have : Nat.floor ((m : ℝ) * ε) < m - k :=
            (Nat.floor_lt (by positivity)).mpr (not_le.mp hmk_eq)
          omega
        let r : Fin (K + 1) := ⟨m - k - istar, by omega⟩
        refine Or.inl (Or.inl ⟨r, ?_⟩)
        have hsub_f : Finset.univ.filter (fun i : Fin m => x < (z i).1) ⊆
            Finset.univ.filter (fun i : Fin m => (bucket (W (z i))).val ≤ r.val) := by
          intro i hi
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [hbucket_le]
          have hur : u r = ((m - k : ℕ) : ℝ) / m - ε := by
            have hnat : istar + r.val = m - k := by dsimp [r]; omega
            simp only [u, hnat]
          rw [hur]
          exact le_trans (hW_bound i (Finset.mem_filter.mp hi).2) h1F_le
        have := Finset.card_le_card hsub_f
        rw [← hcard_gt] at this
        have heq_r : istar + r.val = m - k := by simp [r]; omega
        omega
    · exact Or.inr hu
  -- Apply `exists_dkw_lambda` and `dkw_finite_bound`.
  have ha_gt : ε < (istar : ℝ) / m := (lt_div_iff₀ hm_pos).mpr (by linarith)
  have ha_le1 : (istar : ℝ) / m ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast histar_le)
  obtain ⟨l, hl, hl_bd⟩ := exists_dkw_lambda hε ha_gt ha_le1
  let δstar : ℝ := (1 + l) ^ m * Real.exp (2 * (m : ℝ) * ε ^ 2)
  have hδ_pos : 0 < δstar := mul_pos (pow_pos (by linarith) m) (Real.exp_pos _)
  have hδ_le : ∀ r : Fin (K + 1), δstar ≤ (1 + l / u r) ^ (m - K + r.val) := by
    intro r
    let pr : ℝ := ((istar + r.val : ℕ) : ℝ) / m
    have hpr_mem : pr ∈ Icc ((istar : ℝ) / m) 1 := by
      constructor
      · exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_add_right istar r.val) hm_pos.le
      · exact (div_le_one hm_pos).mpr (by exact_mod_cast (by omega : istar + r.val ≤ m))
    have hlog := hl_bd pr hpr_mem
    have hmul : (m : ℝ) * (Real.log (1 + l) - pr * Real.log (1 + l / (pr - ε))) ≤
        -2 * (m : ℝ) * ε ^ 2 := by nlinarith
    have heq_u : pr - ε = u r := rfl
    have heq_e : (m : ℝ) * pr = ((m - K + r.val : ℕ) : ℝ) := by
      simp only [pr, hmK]; field_simp [hm_pos.ne']
    have hbase : 0 < 1 + l / u r := by linarith [div_pos hl (hu_pos_all r)]
    have hlog_pow : Real.log ((1 + l / u r) ^ (m - K + r.val)) =
        (m : ℝ) * pr * Real.log (1 + l / u r) := by
      rw [Real.log_pow, heq_e]
    have hlog_lhs : Real.log δstar = (m : ℝ) * Real.log (1 + l) + 2 * (m : ℝ) * ε ^ 2 := by
      simp only [δstar]
      rw [Real.log_mul (pow_pos (by linarith) m).ne' (Real.exp_pos _).ne',
          Real.log_pow, Real.log_exp]
    have hlog_le : Real.log δstar ≤ Real.log ((1 + l / u r) ^ (m - K + r.val)) := by
      rw [hlog_lhs, hlog_pow]; rw [heq_u] at hmul; linarith
    exact (Real.log_le_log_iff hδ_pos (pow_pos hbase _)).mp hlog_le
  -- Bound `P E_bad` via `dkw_finite_bound`.
  have hP_Ebad : P.real E_bad ≤ Real.exp (-2 * (m : ℝ) * ε ^ 2) := by
    let badC : Finset (Fin m → Fin (K + 2)) :=
      Finset.univ.filter (fun c =>
        ∃ r : Fin (K + 1), m - K + r.val ≤
          (Finset.univ.filter (fun k : Fin m => (c k).val ≤ r.val)).card)
    have hE_eq : E_bad = ⋃ c ∈ badC, Set.univ.pi (fun i : Fin m => (bucket ∘ W) ⁻¹' {c i}) := by
      ext z; simp only [E_bad, badC, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, Set.mem_pi, Set.mem_preimage, Function.comp_apply,
        Set.mem_singleton_iff, hmK]
      constructor
      · rintro ⟨r, hr⟩
        exact ⟨fun i => bucket (W (z i)), ⟨r, hr⟩, fun _ _ => rfl⟩
      · rintro ⟨c, ⟨r, hr⟩, hz⟩
        refine ⟨r, ?_⟩
        convert hr using 2; ext i; simp [hz i]
    have hP_eq : P.real E_bad = ∑ c ∈ badC, ∏ k : Fin m, p (c k) := by
      rw [hE_eq, Measure.real, measure_biUnion_finset]
      · rw [ENNReal.toReal_sum (fun c _ => measure_ne_top P _)]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [Measure.pi_pi, ENNReal.toReal_prod]
        rfl
      · intro c₁ _ c₂ _ hne
        refine Set.disjoint_left.mpr (fun z h1 h2 => hne (funext fun i => ?_))
        exact (h1 i (Set.mem_univ i)).symm.trans (h2 i (Set.mem_univ i))
      · intro c _
        exact MeasurableSet.univ_pi (fun i => (hbucket_meas.comp hW_meas) (measurableSet_singleton (c i)))
    rw [hP_eq]
    have hfin := dkw_finite_bound hm hl hu_pos hu_mono hu_lt1 hp_nonneg hp_prefix hp_sum
      (fun r => if hr : r < K + 1 then (1 + l / u ⟨r, hr⟩) ^ (m - K + r) else 0)
      (fun r => dif_pos r.isLt) hδ_pos hδ_le
    refine le_trans hfin ?_
    simp only [δstar]
    rw [div_mul_eq_div_div, div_self (pow_pos (by linarith) m).ne', one_div, ← Real.exp_neg]
    exact le_of_eq (congr_arg Real.exp (by ring))
  -- Pull back from `P` to `μ` via `Measure.pi_map_pi`!
  have hfst_map : P.map (fun z : Fin m → ℝ × ℝ => fun i => (z i).1) =
      Measure.pi (fun _ : Fin m => ν) := by
    have h1 : P.map (fun z : Fin m → ℝ × ℝ => fun i => (z i).1) =
        Measure.pi (fun _ : Fin m => ρ.map Prod.fst) := by
      simpa [P] using (Measure.pi_map_pi (μ := fun _ : Fin m => ρ)
        (f := fun _ : Fin m => (Prod.fst : ℝ × ℝ → ℝ)) (fun _ => measurable_fst.aemeasurable))
    have h2 : ρ.map Prod.fst = ν := by
      simp [ρ, Measure.map_fst_prod]
    rw [h1, show (fun _ : Fin m => ρ.map Prod.fst) = (fun _ : Fin m => ν) by funext _; exact h2]
  have hμ_le_P : μ {ω | ∃ x : ℝ, ε ≤ μ.real (X 0 ⁻¹' Iic x) -
      ((Finset.univ.filter (fun i : Fin m => X i ω ≤ x)).card : ℝ) / m} ≤ P E_bad := by
    rw [hpre]
    have hfst_meas : Measurable (fun z : Fin m → ℝ × ℝ => fun i => (z i).1) :=
      measurable_pi_lambda _ (fun i => measurable_fst.comp (measurable_pi_apply i))
    have h1 : μ ((fun ω i => X i ω) ⁻¹' badX) = (Measure.pi (fun _ : Fin m => ν)) badX := by
      rw [← hmap_X, Measure.map_apply (measurable_pi_lambda _ hmeas) hbadX_meas]
    have h2 : (Measure.pi (fun _ : Fin m => ν)) badX =
        P ((fun z : Fin m → ℝ × ℝ => fun i => (z i).1) ⁻¹' badX) := by
      rw [← hfst_map, Measure.map_apply hfst_meas hbadX_meas]
    calc μ ((fun ω i => X i ω) ⁻¹' badX)
        = P ((fun z : Fin m → ℝ × ℝ => fun i => (z i).1) ⁻¹' badX) := h1.trans h2
      _ ≤ P (E_bad ∪ E_zero ∪ E_unitᶜ) := measure_mono hsub_all
      _ ≤ P (E_bad ∪ E_zero) + P E_unitᶜ := measure_union_le _ _
      _ ≤ P E_bad + P E_zero + P E_unitᶜ := add_le_add (measure_union_le _ _) le_rfl
      _ = P E_bad := by rw [hE_zero_null, hE_unit_compl, add_zero, add_zero]
  exact le_trans (ENNReal.toReal_mono (measure_ne_top P _) hμ_le_P) hP_Ebad

/-! ### Part 5: Layer-cake representation and deduction of `mo-245620-c2` -/

private lemma integral_sub_eq_setIntegral_one_sub_cdf
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY : Measurable Y) {a b : ℝ} (_hab : a ≤ b)
    (hbnd : ∀ᵐ ω ∂μ, a ≤ Y ω ∧ Y ω ≤ b) :
    ∫ ω, Y ω ∂μ - a = ∫ x in Ioc a b, (1 - μ.real (Y ⁻¹' Iic x)) := by
  have hint_Y : Integrable Y μ :=
    Integrable.of_bound hY.aestronglyMeasurable (max |a| |b|) (by
      filter_upwards [hbnd] with ω hω
      simp only [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
                        by linarith [le_abs_self b, le_max_right |a| |b|]⟩)
  have hL : ∫ ω, Y ω ∂μ - a = ∫ ω, (Y ω - a) ∂μ := by
    rw [integral_sub hint_Y (integrable_const a), integral_const, probReal_univ]
    simp
  rw [hL]
  let φ : Ω × ℝ → ℝ := Set.indicator {p : Ω × ℝ | p.2 < Y p.1} (fun _ => 1)
  have hφ_meas : Measurable φ :=
    measurable_const.indicator (measurableSet_lt measurable_snd (hY.comp measurable_fst))
  let μx : Measure ℝ := volume.restrict (Ioc a b)
  have : IsFiniteMeasure μx := ⟨by simp [μx, Real.volume_Ioc]⟩
  have hφ_int : Integrable φ (μ.prod μx) :=
    Integrable.of_bound hφ_meas.aestronglyMeasurable 1 (Eventually.of_forall fun p => by
      simp only [φ, Set.indicator, Real.norm_eq_abs]; split_ifs <;> norm_num)
  have hswap := integral_prod_symm φ hφ_int
  have h1 : ∫ ω, (∫ x, φ (ω, x) ∂μx) ∂μ = ∫ ω, (Y ω - a) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hbnd] with ω ⟨hlo, hhi⟩
    have hset : (fun x => φ (ω, x)) = Set.indicator (Iio (Y ω)) (1 : ℝ → ℝ) := by
      ext x; simp [φ, Set.indicator]
    rw [hset, integral_indicator_one measurableSet_Iio, Measure.real,
        Measure.restrict_apply measurableSet_Iio]
    have : Iio (Y ω) ∩ Ioc a b = Ioo a (Y ω) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, le_trans h2.le hhi⟩
    rw [this, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
  have h2 : ∫ x, (∫ ω, φ (ω, x) ∂μ) ∂μx = ∫ x in Ioc a b, (1 - μ.real (Y ⁻¹' Iic x)) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hset : (fun ω => φ (ω, x)) = Set.indicator {ω | x < Y ω} (1 : Ω → ℝ) := by
      ext ω; simp [φ, Set.indicator]
    change ∫ ω, φ (ω, x) ∂μ = 1 - μ.real (Y ⁻¹' Iic x)
    rw [hset, integral_indicator_one (measurableSet_lt measurable_const hY)]
    have hcompl : {ω | x < Y ω} = (Y ⁻¹' Iic x)ᶜ := by ext ω; simp
    rw [hcompl, Measure.real, measure_compl (hY measurableSet_Iic) (measure_ne_top μ _),
        measure_univ, ENNReal.toReal_sub_of_le (by simpa [measure_univ] using measure_mono (μ := μ) (subset_univ (Y ⁻¹' Iic x))) ENNReal.one_ne_top,
        ENNReal.toReal_one]
    rfl
  rw [← h1, ← integral_prod φ hφ_int, hswap, h2]

private lemma emp_mean_sub_eq_setIntegral
    {n : ℕ} (y : Fin (n + 1) → ℝ) {a M : ℝ}
    (hlo : ∀ i, a ≤ y i) (hhi : ∀ i, y i ≤ M) :
    (∑ i, y i) / (n + 1 : ℝ) - a =
      ∫ x in Ioc a M, (1 - ((Finset.univ.filter (fun i : Fin (n + 1) => y i ≤ x)).card : ℝ) / (n + 1 : ℝ)) := by
  have hm_pos : (0 : ℝ) < n + 1 := by positivity
  have hterm : ∀ x : ℝ,
      1 - ((Finset.univ.filter (fun i : Fin (n + 1) => y i ≤ x)).card : ℝ) / (n + 1 : ℝ) =
      (∑ i : Fin (n + 1), Set.indicator (Iio (y i)) (fun _ => (1 : ℝ)) x) / (n + 1 : ℝ) := by
    intro x
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (n + 1)))) (p := fun i => y i ≤ x)
    simp only [Finset.card_univ, Fintype.card_fin, not_le] at hpart
    have hsum_ind : ∑ i : Fin (n + 1), Set.indicator (Iio (y i)) (fun _ => (1 : ℝ)) x =
        ((Finset.univ.filter (fun i : Fin (n + 1) => x < y i)).card : ℝ) := by
      simp [Set.indicator, Finset.sum_boole]
    rw [hsum_ind]
    have hcast : ((Finset.univ.filter (fun i : Fin (n + 1) => y i ≤ x)).card : ℝ) +
        ((Finset.univ.filter (fun i : Fin (n + 1) => x < y i)).card : ℝ) = (n + 1 : ℝ) := by
      exact_mod_cast hpart
    field_simp [hm_pos.ne']
    linarith
  simp_rw [hterm]
  rw [integral_div, integral_finsetSum]
  · have hsum_eq : ∑ i : Fin (n + 1), ∫ x in Ioc a M, Set.indicator (Iio (y i)) (fun _ => (1 : ℝ)) x =
        ∑ i, y i - a * (n + 1 : ℝ) := by
      rw [show ∑ i, y i - a * (n + 1 : ℝ) = ∑ i : Fin (n + 1), (y i - a) by
            rw [Finset.sum_sub_distrib]; simp [mul_comm]]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      change ∫ x in Ioc a M, Set.indicator (Iio (y i)) (1 : ℝ → ℝ) x = y i - a
      rw [integral_indicator_one measurableSet_Iio, Measure.real,
          Measure.restrict_apply measurableSet_Iio]
      have : Iio (y i) ∩ Ioc a M = Ioo a (y i) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
        constructor
        · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨h2, h1, le_trans h2.le (hhi i)⟩
      rw [this, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [hlo i])]
    rw [hsum_eq]
    field_simp [hm_pos.ne']
  · intro i _
    exact Integrable.of_bound
      ((measurable_const.indicator measurableSet_Iio).aestronglyMeasurable) 1
      (Eventually.of_forall fun x => by simp [Set.indicator]; split_ifs <;> norm_num)

private lemma main_bound (strict : Bool)
    (Ω : Type) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (X : Fin (n + 1) → Ω → ℝ) (a b δ : ℝ)
    (hmeas : ∀ i, Measurable (X i))
    (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hbnd : ∀ i, ∀ᵐ ω ∂μ, a ≤ X i ω ∧ X i ω ≤ b)
    (hnondeg : strict = true → ¬ (∀ᵐ ω ∂μ, X 0 ω = a))
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    1 - δ ≤
      (μ {ω | if strict then
          (∫ t, X 0 t ∂μ) >
            (∑ i, X i ω) / (n + 1 : ℝ) -
              (OMA.S_mo_245620_c2.sampleMax X ω - a) *
                Real.sqrt (Real.log (1 / δ) / (2 * (n + 1 : ℝ)))
        else
          (∫ t, X 0 t ∂μ) ≥
            (∑ i, X i ω) / (n + 1 : ℝ) -
              (OMA.S_mo_245620_c2.sampleMax X ω - a) *
                Real.sqrt (Real.log (1 / δ) / (2 * (n + 1 : ℝ)))}).toReal := by
  let m : ℕ := n + 1
  have hm : 0 < m := Nat.succ_pos n
  have hm_pos : (0 : ℝ) < m := by positivity
  let ε : ℝ := Real.sqrt (Real.log (1 / δ) / (2 * (m : ℝ)))
  have hlog_pos : 0 < Real.log (1 / δ) :=
    Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hε_pos : 0 < ε := Real.sqrt_pos.mpr (div_pos hlog_pos (by positivity))
  have hexp_eq : Real.exp (-2 * (m : ℝ) * ε ^ 2) = δ := by
    simp only [ε]
    rw [Real.sq_sqrt (div_nonneg hlog_pos.le (by positivity))]
    rw [show -2 * (m : ℝ) * (Real.log (1 / δ) / (2 * (m : ℝ))) = -Real.log (1 / δ) by
          field_simp [hm_pos.ne']]
    rw [Real.exp_neg, Real.exp_log (div_pos one_pos hδ0), one_div, inv_inv]
  have hab : a ≤ b := by
    have hmem : ∀ᵐ ω ∂μ, a ≤ X 0 ω ∧ X 0 ω ≤ b := hbnd 0
    have : ∃ ω, a ≤ X 0 ω ∧ X 0 ω ≤ b := Eventually.exists hmem
    obtain ⟨ω, h1, h2⟩ := this; linarith
  have hbnd_all : ∀ᵐ ω ∂μ, ∀ i : Fin m, a ≤ X i ω ∧ X i ω ≤ b := ae_all_iff.mpr hbnd
  -- Strict mean > a when `¬ (∀ᵐ ω, X 0 ω = a)`.
  have hmean_gt_a : strict = true → a < ∫ t, X 0 t ∂μ := by
    intro hs
    have hint : Integrable (fun t => X 0 t - a) μ :=
      Integrable.of_bound ((hmeas 0).sub measurable_const).aestronglyMeasurable (b - a) (by
        filter_upwards [hbnd 0] with ω ⟨h1, h2⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith)
    have hnn : 0 ≤ᵐ[μ] (fun t => X 0 t - a) := by
      filter_upwards [hbnd 0] with ω ⟨h1, _⟩; exact sub_nonneg.mpr h1
    have hsupp : μ (Function.support (fun t => X 0 t - a)) ≠ 0 := by
      intro h0
      apply hnondeg hs
      filter_upwards [compl_mem_ae_iff.mpr h0] with ω hω
      rw [Set.mem_compl_iff, Function.mem_support, not_not] at hω
      linarith
    have hpos : 0 < ∫ t, (X 0 t - a) ∂μ :=
      (integral_pos_iff_support_of_nonneg_ae hnn hint).mpr (pos_iff_ne_zero.mpr hsupp)
    have hintX : Integrable (X 0) μ := by
      have := hint.add (integrable_const a)
      exact this.congr (Eventually.of_forall fun t => by simp)
    rw [integral_sub hintX (integrable_const a), integral_const, probReal_univ] at hpos
    simp at hpos; linarith
  -- Layer-cake for `μ`.
  have hlc_mean : ∫ t, X 0 t ∂μ - a = ∫ x in Ioc a b, (1 - μ.real (X 0 ⁻¹' Iic x)) :=
    integral_sub_eq_setIntegral_one_sub_cdf μ (hmeas 0) hab (hbnd 0)
  let evGood : Set Ω := {ω | if strict then
      (∫ t, X 0 t ∂μ) >
        (∑ i, X i ω) / (n + 1 : ℝ) -
          (OMA.S_mo_245620_c2.sampleMax X ω - a) * ε
    else
      (∫ t, X 0 t ∂μ) ≥
        (∑ i, X i ω) / (n + 1 : ℝ) -
          (OMA.S_mo_245620_c2.sampleMax X ω - a) * ε}
  have hmem_cdf_int : ∀ M : ℝ, a ≤ M → M ≤ b →
      Integrable (fun x => 1 - μ.real (X 0 ⁻¹' Iic x)) (volume.restrict (Ioc a M)) := fun M _ _ => by
    have : IsProbabilityMeasure (μ.map (X 0)) := Measure.isProbabilityMeasure_map (hmeas 0).aemeasurable
    have heq_f : (fun x => 1 - cdfLe (μ.map (X 0)) x) = (fun x => 1 - μ.real (X 0 ⁻¹' Iic x)) := by
      funext x; simp [cdfLe, Measure.real, Measure.map_apply (hmeas 0) measurableSet_Iic]
    exact Integrable.of_bound
      (heq_f ▸ (measurable_const.sub (measurable_cdfLe (μ.map (X 0)))).aestronglyMeasurable)
      1
      (Eventually.of_forall fun x => by
        have h0 : 0 ≤ μ.real (X 0 ⁻¹' Iic x) := measureReal_nonneg
        have h1 : μ.real (X 0 ⁻¹' Iic x) ≤ 1 := by
          have := measureReal_mono (μ := μ) (subset_univ (X 0 ⁻¹' Iic x)); rwa [probReal_univ] at this
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith)
  have hmono_mean : ∀ M : ℝ, a ≤ M → M ≤ b →
      ∫ x in Ioc a M, (1 - μ.real (X 0 ⁻¹' Iic x)) ≤ ∫ t, X 0 t ∂μ - a := by
    intro M haM hMb
    rw [hlc_mean]
    refine setIntegral_mono_set (hmem_cdf_int b hab le_rfl) ?_ ?_
    · exact Eventually.of_forall fun x => by
        have h1 : μ.real (X 0 ⁻¹' Iic x) ≤ 1 := by
          have := measureReal_mono (μ := μ) (subset_univ (X 0 ⁻¹' Iic x)); rwa [probReal_univ] at this
        change 0 ≤ 1 - μ.real (X 0 ⁻¹' Iic x); linarith
    · exact Eventually.of_forall fun x hx => ⟨hx.1, le_trans hx.2 hMb⟩
  -- Case 1: `ε ≥ 1` (bound holds a.s.!).
  by_cases hε1 : 1 ≤ ε
  · have hae_good : ∀ᵐ ω ∂μ, ω ∈ evGood := by
      filter_upwards [hbnd_all] with ω hω
      let M := OMA.S_mo_245620_c2.sampleMax X ω
      have hlo : ∀ i, a ≤ X i ω := fun i => (hω i).1
      have hhi : ∀ i, X i ω ≤ M := fun i => Finset.le_sup' (fun j => X j ω) (Finset.mem_univ i)
      have haM : a ≤ M := le_trans (hlo 0) (hhi 0)
      have hmean_le_M : (∑ i, X i ω) / (n + 1 : ℝ) ≤ M := by
        have : ∑ i : Fin (n + 1), X i ω ≤ (n + 1 : ℝ) * M := by
          calc ∑ i : Fin (n + 1), X i ω ≤ ∑ _i : Fin (n + 1), M := Finset.sum_le_sum (fun i _ => hhi i)
            _ = (n + 1 : ℝ) * M := by simp
        exact (div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)).mpr (by linarith)
      have hrhs_le_a : (∑ i, X i ω) / (n + 1 : ℝ) - (M - a) * ε ≤ a := by
        nlinarith [mul_le_mul_of_nonneg_left hε1 (sub_nonneg.mpr haM)]
      simp only [evGood, Set.mem_ofPred_eq]
      cases hs : strict
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have ha_le : a ≤ ∫ t, X 0 t ∂μ := by
          have := hmono_mean a le_rfl hab
          have hz : ∫ x in Ioc a a, (1 - μ.real (X 0 ⁻¹' Iic x)) = 0 := by simp
          rw [hz] at this; linarith
        linarith
      · simp only [↓reduceIte]
        linarith [hmean_gt_a hs]
    have hmeas_good : MeasurableSet evGood := by
      have hsum_m : Measurable (fun ω => (∑ i, X i ω) / (n + 1 : ℝ)) :=
        (Finset.measurable_sum _ (fun i _ => hmeas i)).div_const _
      have hmax_m : Measurable (OMA.S_mo_245620_c2.sampleMax X) := by
        have hm' := Finset.measurable_sup' (s := (Finset.univ : Finset (Fin (n + 1)))) Finset.univ_nonempty (f := X) (fun i _ => hmeas i)
        have heq_m : (Finset.univ.sup' Finset.univ_nonempty X) = OMA.S_mo_245620_c2.sampleMax X := by
          funext ω; simp [OMA.S_mo_245620_c2.sampleMax, Finset.sup'_apply]
        rwa [heq_m] at hm'
      have hrhs_m : Measurable (fun ω =>
          (∑ i, X i ω) / (n + 1 : ℝ) - (OMA.S_mo_245620_c2.sampleMax X ω - a) * ε) :=
        hsum_m.sub ((hmax_m.sub measurable_const).mul measurable_const)
      cases strict
      · exact measurableSet_le hrhs_m measurable_const
      · exact measurableSet_lt hrhs_m measurable_const
    have hprob1 : μ evGood = 1 := by
      have hc0 : μ evGoodᶜ = 0 := ae_iff.mp hae_good
      have htot := measure_add_measure_compl (μ := μ) hmeas_good
      rw [hc0, add_zero, measure_univ] at htot; exact htot
    have hev_eq : {ω | if strict then
        (∫ t, X 0 t ∂μ) > (∑ i, X i ω) / (n + 1 : ℝ) -
          (OMA.S_mo_245620_c2.sampleMax X ω - a) * Real.sqrt (Real.log (1 / δ) / (2 * (n + 1 : ℝ)))
      else (∫ t, X 0 t ∂μ) ≥ (∑ i, X i ω) / (n + 1 : ℝ) -
          (OMA.S_mo_245620_c2.sampleMax X ω - a) * Real.sqrt (Real.log (1 / δ) / (2 * (n + 1 : ℝ)))} = evGood := by
      simp only [evGood, ε, m, Nat.cast_add, Nat.cast_one]
    rw [hev_eq, hprob1, ENNReal.toReal_one]; linarith
  -- Case 2: `0 < ε < 1`.
  have hε_lt1 : ε < 1 := not_le.mp hε1
  let evBad : Set Ω := {ω | ∃ x : ℝ, ε ≤ μ.real (X 0 ⁻¹' Iic x) -
      ((Finset.univ.filter (fun i : Fin m => X i ω ≤ x)).card : ℝ) / m}
  have : NeZero m := ⟨hm.ne'⟩
  have hdkw : (μ evBad).toReal ≤ δ := hexp_eq ▸ dkw_one_sided μ hm X hmeas hindep hident hε_pos hε_lt1
  have hsub_compl : evGoodᶜ ⊆ evBad ∪ {ω | ∀ i : Fin m, a ≤ X i ω ∧ X i ω ≤ b}ᶜ := by
    intro ω hω
    by_cases hωb : ∀ i : Fin m, a ≤ X i ω ∧ X i ω ≤ b
    · left
      by_contra hnotbad
      simp only [evBad, Set.mem_ofPred_eq, not_exists, not_le] at hnotbad
      let M := OMA.S_mo_245620_c2.sampleMax X ω
      have hlo : ∀ i, a ≤ X i ω := fun i => (hωb i).1
      have hhi : ∀ i, X i ω ≤ M := fun i => Finset.le_sup' (fun j => X j ω) (Finset.mem_univ i)
      have haM : a ≤ M := le_trans (hlo 0) (hhi 0)
      have hMb : M ≤ b := Finset.sup'_le _ _ (fun i _ => (hωb i).2)
      apply hω
      simp only [evGood, Set.mem_ofPred_eq]
      cases hs : strict
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have heq := emp_mean_sub_eq_setIntegral (fun i => X i ω) hlo hhi
        have hstep : (∑ i, X i ω) / (n + 1 : ℝ) - a - (M - a) * ε =
            ∫ x in Ioc a M, (1 - ((Finset.univ.filter (fun i : Fin (n + 1) => X i ω ≤ x)).card : ℝ) / (n + 1 : ℝ) - ε) := by
          rw [integral_sub]
          · rw [← heq, integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
                ENNReal.toReal_ofReal (by linarith)]
            simp [smul_eq_mul]
          · exact Integrable.of_bound
              (by
                refine (measurable_const.sub ?_).aestronglyMeasurable
                have : Measurable (fun x : ℝ => ∑ i : Fin (n + 1), Set.indicator (Ici (X i ω)) (fun _ => (1 : ℝ)) x) :=
                  Finset.measurable_sum _ (fun i _ => measurable_const.indicator measurableSet_Ici)
                exact (show (fun x : ℝ => ((Finset.univ.filter (fun i : Fin (n + 1) => X i ω ≤ x)).card : ℝ) / (n + 1 : ℝ)) =
                    (fun x => (∑ i : Fin (n + 1), Set.indicator (Ici (X i ω)) (fun _ => (1 : ℝ)) x) / (n + 1 : ℝ)) by
                      funext x; simp [Set.indicator, Finset.sum_boole]) ▸ (this.div_const (n + 1 : ℝ)))
              1
              (Eventually.of_forall fun x => by
                have hc : (Finset.univ.filter (fun i : Fin (n + 1) => X i ω ≤ x)).card ≤ n + 1 := by
                  calc _ ≤ (Finset.univ : Finset (Fin (n + 1))).card := Finset.card_filter_le _ _
                    _ = n + 1 := by simp
                have hcr : 0 ≤ ((Finset.univ.filter (fun i : Fin (n + 1) => X i ω ≤ x)).card : ℝ) / (n + 1 : ℝ) := by positivity
                have hcl : ((Finset.univ.filter (fun i : Fin (n + 1) => X i ω ≤ x)).card : ℝ) / (n + 1 : ℝ) ≤ 1 :=
                  (div_le_one (by positivity)).mpr (by exact_mod_cast hc)
                rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith)
          · exact integrable_const ε
        have hle_int : ∫ x in Ioc a M, (1 - ((Finset.univ.filter (fun i : Fin (n + 1) => X i ω ≤ x)).card : ℝ) / (n + 1 : ℝ) - ε) ≤
            ∫ x in Ioc a M, (1 - μ.real (X 0 ⁻¹' Iic x)) := by
          refine setIntegral_mono_on ?_ (hmem_cdf_int M haM hMb) measurableSet_Ioc (fun x _ => ?_)
          · exact (Integrable.sub
              (Integrable.of_bound
                (by
                  refine (measurable_const.sub ?_).aestronglyMeasurable
                  have : Measurable (fun x : ℝ => ∑ i : Fin (n + 1), Set.indicator (Ici (X i ω)) (fun _ => (1 : ℝ)) x) :=
                    Finset.measurable_sum _ (fun i _ => measurable_const.indicator measurableSet_Ici)
                  exact (show (fun x : ℝ => ((Finset.univ.filter (fun i : Fin (n + 1) => X i ω ≤ x)).card : ℝ) / (n + 1 : ℝ)) =
                      (fun x => (∑ i : Fin (n + 1), Set.indicator (Ici (X i ω)) (fun _ => (1 : ℝ)) x) / (n + 1 : ℝ)) by
                        funext x; simp [Set.indicator, Finset.sum_boole]) ▸ (this.div_const (n + 1 : ℝ)))
                1
                (Eventually.of_forall fun x => by
                  have hc : (Finset.univ.filter (fun i : Fin (n + 1) => X i ω ≤ x)).card ≤ n + 1 := by
                    calc _ ≤ (Finset.univ : Finset (Fin (n + 1))).card := Finset.card_filter_le _ _
                      _ = n + 1 := by simp
                  have hcr : 0 ≤ ((Finset.univ.filter (fun i : Fin (n + 1) => X i ω ≤ x)).card : ℝ) / (n + 1 : ℝ) := by positivity
                  have hcl : ((Finset.univ.filter (fun i : Fin (n + 1) => X i ω ≤ x)).card : ℝ) / (n + 1 : ℝ) ≤ 1 :=
                    (div_le_one (by positivity)).mpr (by exact_mod_cast hc)
                  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith))
              (integrable_const ε))
          · have hlt : μ.real (X 0 ⁻¹' Iic x) - ((Finset.univ.filter (fun i : Fin m => X i ω ≤ x)).card : ℝ) / m < ε :=
              hnotbad x
            simp only [m, Nat.cast_add, Nat.cast_one] at hlt
            linarith
        have htot := le_trans hle_int (hmono_mean M haM hMb)
        linarith
      · simp only [↓reduceIte]
        rcases eq_or_lt_of_le haM with haM_eq | haM_lt
        · have halleq : ∀ i, X i ω = a := fun i => le_antisymm (haM_eq ▸ hhi i) (hlo i)
          have hsum_eq : (∑ i, X i ω) / (n + 1 : ℝ) = a := by
            simp_rw [halleq]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; field_simp [(by positivity : (n + 1 : ℝ) ≠ 0)]
          rw [hsum_eq, show OMA.S_mo_245620_c2.sampleMax X ω = M from rfl, ← haM_eq, sub_self, zero_mul, sub_zero]
          exact hmean_gt_a hs
        · have heq := emp_mean_sub_eq_setIntegral (fun i => X i ω) hlo hhi
          let empI : ℝ → ℝ := fun x =>
            1 - ((Finset.univ.filter (fun i : Fin (n + 1) => X i ω ≤ x)).card : ℝ) / (n + 1 : ℝ) - ε
          have hemp_int : Integrable empI (volume.restrict (Ioc a M)) := by
            refine Integrable.sub ?_ (integrable_const ε)
            exact Integrable.of_bound
              (by
                refine (measurable_const.sub ?_).aestronglyMeasurable
                have : Measurable (fun x : ℝ => ∑ i : Fin (n + 1), Set.indicator (Ici (X i ω)) (fun _ => (1 : ℝ)) x) :=
                  Finset.measurable_sum _ (fun i _ => measurable_const.indicator measurableSet_Ici)
                exact (show (fun x : ℝ => ((Finset.univ.filter (fun i : Fin (n + 1) => X i ω ≤ x)).card : ℝ) / (n + 1 : ℝ)) =
                    (fun x => (∑ i : Fin (n + 1), Set.indicator (Ici (X i ω)) (fun _ => (1 : ℝ)) x) / (n + 1 : ℝ)) by
                      funext x; simp [Set.indicator, Finset.sum_boole]) ▸ (this.div_const (n + 1 : ℝ)))
              1
              (Eventually.of_forall fun x => by
                have hc : (Finset.univ.filter (fun i : Fin (n + 1) => X i ω ≤ x)).card ≤ n + 1 := by
                  calc _ ≤ (Finset.univ : Finset (Fin (n + 1))).card := Finset.card_filter_le _ _
                    _ = n + 1 := by simp
                have hcr : 0 ≤ ((Finset.univ.filter (fun i : Fin (n + 1) => X i ω ≤ x)).card : ℝ) / (n + 1 : ℝ) := by positivity
                have hcl : ((Finset.univ.filter (fun i : Fin (n + 1) => X i ω ≤ x)).card : ℝ) / (n + 1 : ℝ) ≤ 1 :=
                  (div_le_one (by positivity)).mpr (by exact_mod_cast hc)
                rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith)
          have hstep : (∑ i, X i ω) / (n + 1 : ℝ) - a - (M - a) * ε =
              ∫ x in Ioc a M, empI x := by
            simp only [empI]
            rw [integral_sub]
            · rw [← heq, integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
                  ENNReal.toReal_ofReal (by linarith)]
              simp [smul_eq_mul]
            · have h := hemp_int.add (integrable_const ε)
              exact h.congr (Eventually.of_forall fun x => by dsimp [empI]; ring)
            · exact integrable_const ε
          have hlt_all : ∀ x, empI x < 1 - μ.real (X 0 ⁻¹' Iic x) := fun x => by
            have hlt : μ.real (X 0 ⁻¹' Iic x) - ((Finset.univ.filter (fun i : Fin m => X i ω ≤ x)).card : ℝ) / m < ε :=
              hnotbad x
            simp only [m, Nat.cast_add, Nat.cast_one] at hlt
            simp only [empI]; linarith
          have hpos_diff : 0 < ∫ x in Ioc a M, ((1 - μ.real (X 0 ⁻¹' Iic x)) - empI x) := by
            rw [integral_pos_iff_support_of_nonneg_ae
                  (Eventually.of_forall fun x => sub_nonneg.mpr (hlt_all x).le)
                  ((hmem_cdf_int M haM hMb).sub hemp_int)]
            have hsup : Function.support (fun x => (1 - μ.real (X 0 ⁻¹' Iic x)) - empI x) = Set.univ := by
              ext x; simp only [Function.mem_support, ne_eq, Set.mem_univ, iff_true]
              exact (sub_pos.mpr (hlt_all x)).ne'
            rw [hsup, Measure.restrict_apply_univ, Real.volume_Ioc]
            exact ENNReal.ofReal_pos.mpr (by linarith)
          rw [integral_sub (hmem_cdf_int M haM hMb) hemp_int] at hpos_diff
          have htot := hmono_mean M haM hMb
          linarith
    · right; exact hωb
  -- `1 - δ ≤ (μ evGood).toReal` from `μ evGoodᶜ ≤ μ evBad ≤ δ`.
  have hnull_bnd : μ {ω | ∀ i : Fin m, a ≤ X i ω ∧ X i ω ≤ b}ᶜ = 0 := ae_iff.mp hbnd_all
  have hcompl_le : μ evGoodᶜ ≤ μ evBad :=
    le_trans (measure_mono hsub_compl) (by
      calc μ (evBad ∪ {ω | ∀ i : Fin m, a ≤ X i ω ∧ X i ω ≤ b}ᶜ)
          ≤ μ evBad + μ {ω | ∀ i : Fin m, a ≤ X i ω ∧ X i ω ≤ b}ᶜ := measure_union_le _ _
        _ = μ evBad := by rw [hnull_bnd, add_zero])
  have hmeas_good : MeasurableSet evGood := by
    have hsum_m : Measurable (fun ω => (∑ i, X i ω) / (n + 1 : ℝ)) :=
      (Finset.measurable_sum _ (fun i _ => hmeas i)).div_const _
    have hmax_m : Measurable (OMA.S_mo_245620_c2.sampleMax X) := by
      have hm' := Finset.measurable_sup' (s := (Finset.univ : Finset (Fin (n + 1)))) Finset.univ_nonempty (f := X) (fun i _ => hmeas i)
      have heq_m : (Finset.univ.sup' Finset.univ_nonempty X) = OMA.S_mo_245620_c2.sampleMax X := by
        funext ω; simp [OMA.S_mo_245620_c2.sampleMax, Finset.sup'_apply]
      rwa [heq_m] at hm'
    have hrhs_m : Measurable (fun ω =>
        (∑ i, X i ω) / (n + 1 : ℝ) - (OMA.S_mo_245620_c2.sampleMax X ω - a) * ε) :=
      hsum_m.sub ((hmax_m.sub measurable_const).mul measurable_const)
    cases strict
    · exact measurableSet_le hrhs_m measurable_const
    · exact measurableSet_lt hrhs_m measurable_const
  have hadd : (μ evGood).toReal + (μ evGoodᶜ).toReal = 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),
        measure_add_measure_compl hmeas_good, measure_univ, ENNReal.toReal_one]
  have hcle : (μ evGoodᶜ).toReal ≤ δ :=
    le_trans (ENNReal.toReal_mono (measure_ne_top μ _) hcompl_le) hdkw
  have hev_eq : {ω | if strict then
      (∫ t, X 0 t ∂μ) > (∑ i, X i ω) / (n + 1 : ℝ) -
        (OMA.S_mo_245620_c2.sampleMax X ω - a) * Real.sqrt (Real.log (1 / δ) / (2 * (n + 1 : ℝ)))
    else (∫ t, X 0 t ∂μ) ≥ (∑ i, X i ω) / (n + 1 : ℝ) -
        (OMA.S_mo_245620_c2.sampleMax X ω - a) * Real.sqrt (Real.log (1 / δ) / (2 * (n + 1 : ℝ)))} = evGood := by
    simp only [evGood, ε, m, Nat.cast_add, Nat.cast_one]
  rw [hev_eq]; linarith

end OMA.P_mo_245620_c2

theorem OMA.solution : type_of% @OMA.S_mo_245620_c2.main :=
  ⟨fun Ω _ μ _ n X a b δ hmeas hindep hident hbnd hδ0 hδ1 => by
      simpa using OMA.P_mo_245620_c2.main_bound false Ω μ n X a b δ hmeas hindep hident hbnd
        (by intro h; cases h) hδ0 hδ1,
   fun Ω _ μ _ n X a b δ hmeas hindep hident hbnd hnondeg hδ0 hδ1 => by
      simpa using OMA.P_mo_245620_c2.main_bound true Ω μ n X a b δ hmeas hindep hident hbnd
        (fun _ => hnondeg) hδ0 hδ1⟩
