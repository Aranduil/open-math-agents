import OMAReductions.R_wp_in_meissner_body_R1_H2_R1

namespace OMA.Proof_wp_in_meissner_body_R1_H2_R1_H1

open MeasureTheory Finset
open OMA.S_wp_in_meissner_body
open scoped Pointwise

private noncomputable def m₀ : ℝ := 643591 / 1000000
private noncomputable def R₀ : ℝ := 597 / 1000
private noncomputable def ψ (r : ℝ) : ℝ := 2 * (r ^ 2 + 3 * m₀) / (r ^ 2 + m₀) ^ 2
private noncomputable def F (x : E) : E := (2 / (‖x‖ ^ 2 + m₀)) • x
private noncomputable def Φ (t : ℝ) (x : E) : E := x + t • F x

private lemma m₀_pos : 0 < m₀ := by norm_num [m₀]
private lemma R₀_sq_add_m₀ : R₀ ^ 2 + m₀ = 1 := by norm_num [R₀, m₀]

private lemma clm_det_fin3 (L : E →L[ℝ] E) :
    L.det = (Matrix.of fun i j : Fin 3 => (L (EuclideanSpace.single j (1 : ℝ))) i).det := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have h1 : L.det = (LinearMap.toMatrix b.toBasis b.toBasis L.toLinearMap).det := by
    rw [ContinuousLinearMap.det, LinearMap.det_toMatrix]
  rw [h1]
  congr 1

private lemma norm_sq_fin3 (x : E) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

private lemma inner_fin3 (x y : E) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp [mul_comm]

private lemma Φ_bijective {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 100) :
    Function.Bijective (Φ t) := by
  let g : ℝ → ℝ := fun r => r * (1 + 2 * t / (r ^ 2 + m₀))
  have hm : 0 < m₀ := m₀_pos
  have hg_deriv : ∀ r : ℝ, HasDerivAt g (1 + 2 * t * (m₀ - r ^ 2) / (r ^ 2 + m₀) ^ 2) r := by
    intro r
    have hd : r ^ 2 + m₀ ≠ 0 := by positivity
    have h1 : HasDerivAt (fun s : ℝ => 2 * t / (s ^ 2 + m₀))
        (-(2 * t * (2 * r)) / (r ^ 2 + m₀) ^ 2) r := by
      have hden : HasDerivAt (fun s : ℝ => s ^ 2 + m₀) (2 * r) r :=
        ((hasDerivAt_pow 2 r).add_const m₀).congr_deriv (by ring)
      exact ((hasDerivAt_const r (2 * t)).div hden hd).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ => 1 + 2 * t / (s ^ 2 + m₀))
        (-(2 * t * (2 * r)) / (r ^ 2 + m₀) ^ 2) r :=
      ((hasDerivAt_const r (1 : ℝ)).add h1).congr_deriv (by ring)
    exact ((hasDerivAt_id r).mul h2).congr_deriv (by dsimp only [id_eq]; field_simp [hd]; ring)
  have hg_pos_deriv : ∀ r : ℝ, 0 < 1 + 2 * t * (m₀ - r ^ 2) / (r ^ 2 + m₀) ^ 2 := by
    intro r
    have hd : 0 < (r ^ 2 + m₀) ^ 2 := by positivity
    have hrew : 1 + 2 * t * (m₀ - r ^ 2) / (r ^ 2 + m₀) ^ 2 =
        ((r ^ 2 + m₀) ^ 2 + 2 * t * (m₀ - r ^ 2)) / (r ^ 2 + m₀) ^ 2 := by
      field_simp [hd.ne']
    rw [hrew, div_pos_iff_of_pos_right hd]
    have hm_gt : (1 / 2 : ℝ) < m₀ := by norm_num [m₀]
    nlinarith [sq_nonneg r, sq_nonneg (r ^ 2 + m₀)]
  have hg_mono : StrictMono g :=
    strictMono_of_deriv_pos fun r => by rw [(hg_deriv r).deriv]; exact hg_pos_deriv r
  have hg_cont : Continuous g :=
    continuous_id.mul (continuous_const.add (continuous_const.div (by fun_prop) fun r => by positivity))
  have hΦ_eq : ∀ x : E, Φ t x = (1 + 2 * t / (‖x‖ ^ 2 + m₀)) • x := by
    intro x; unfold Φ F; rw [smul_smul, add_smul, one_smul]; ring_nf
  have hΦ_norm : ∀ x : E, ‖Φ t x‖ = g ‖x‖ := by
    intro x
    rw [hΦ_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
    dsimp [g]; ring
  constructor
  · intro x₁ x₂ h
    have hn : g ‖x₁‖ = g ‖x₂‖ := by rw [← hΦ_norm, ← hΦ_norm, h]
    have hnorm : ‖x₁‖ = ‖x₂‖ := hg_mono.injective hn
    rw [hΦ_eq, hΦ_eq, hnorm] at h
    have hpos : (1 + 2 * t / (‖x₂‖ ^ 2 + m₀)) ≠ 0 := by positivity
    exact smul_right_injective E hpos h
  · intro y
    by_cases hy : y = 0
    · refine ⟨0, ?_⟩; rw [hy, hΦ_eq, smul_zero]
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hg0 : g 0 = 0 := by simp [g]
      have hgy : ‖y‖ ≤ g ‖y‖ := by
        dsimp [g]
        have : 0 ≤ 2 * t / (‖y‖ ^ 2 + m₀) := by positivity
        nlinarith
      have hmem : ‖y‖ ∈ Set.Icc (g 0) (g ‖y‖) := ⟨by linarith, hgy⟩
      obtain ⟨r, ⟨hr0, _⟩, hgr⟩ := intermediate_value_Icc hy_pos.le hg_cont.continuousOn hmem
      have hr_pos : 0 < r := by
        by_contra hrle
        have hr0' : r = 0 := le_antisymm (not_lt.mp hrle) hr0
        rw [hr0', hg0] at hgr; linarith
      let x : E := (r / ‖y‖) • y
      have hx_norm : ‖x‖ = r := by
        dsimp [x]
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr0 hy_pos.le),
          div_mul_cancel₀ _ hy_pos.ne']
      refine ⟨x, ?_⟩
      rw [hΦ_eq, hx_norm]
      dsimp [x]
      rw [smul_smul]
      have hcoef : (1 + 2 * t / (r ^ 2 + m₀)) * (r / ‖y‖) = 1 := by
        have h1 : (1 + 2 * t / (r ^ 2 + m₀)) * r = ‖y‖ := by dsimp [g] at hgr; linarith
        rw [← mul_div_assoc, h1, div_self hy_pos.ne']
      rw [hcoef, one_smul]

private noncomputable def Φ' (t : ℝ) (x : E) : E →L[ℝ] E :=
  (1 + 2 * t / (‖x‖ ^ 2 + m₀)) • ContinuousLinearMap.id ℝ E -
    (4 * t / (‖x‖ ^ 2 + m₀) ^ 2) • (innerSL ℝ x).smulRight x

private lemma Φ_hasFDerivAt (t : ℝ) (x : E) : HasFDerivAt (Φ t) (Φ' t x) x := by
  have hm : 0 < m₀ := m₀_pos
  have hd : ‖x‖ ^ 2 + m₀ ≠ 0 := by positivity
  have hsq : HasFDerivAt (fun y : E => ‖y‖ ^ 2) (2 • innerSL ℝ x) x := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) x).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) x)
    have heq : (fun y : E => ‖y‖ ^ 2) = fun y : E => inner ℝ (id y) (id y) := by
      funext y; exact (real_inner_self_eq_norm_sq y).symm
    rw [heq]
    refine h.congr_fderiv ?_
    ext v
    simp [two_smul, real_inner_comm]
  have hden : HasFDerivAt (fun y : E => ‖y‖ ^ 2 + m₀) (2 • innerSL ℝ x) x :=
    hsq.add_const m₀
  have hcoef : HasFDerivAt (fun y : E => 1 + 2 * t / (‖y‖ ^ 2 + m₀))
      ((-(4 * t) / (‖x‖ ^ 2 + m₀) ^ 2) • innerSL ℝ x) x := by
    have hinv : HasFDerivAt (fun y : E => (‖y‖ ^ 2 + m₀)⁻¹)
        ((-((‖x‖ ^ 2 + m₀) ^ 2)⁻¹) • (2 • innerSL ℝ x)) x := by
      have hcomp := ((hasDerivAt_inv hd).hasFDerivAt).comp x hden
      refine hcomp.congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        smul_eq_mul, smul_apply, innerSL_apply_apply]
      ring
    have hmulc := hinv.const_mul (2 * t)
    have hadd := hmulc.const_add (1 : ℝ)
    have hfun : (fun y : E => 1 + 2 * t * (‖y‖ ^ 2 + m₀)⁻¹) =
        (fun y : E => 1 + 2 * t / (‖y‖ ^ 2 + m₀)) := by
      funext y; rw [div_eq_mul_inv]
    rw [hfun] at hadd
    refine hadd.congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
    ring
  have hmul := hcoef.smul (hasFDerivAt_id (𝕜 := ℝ) x)
  have hΦ_eq : Φ t = fun y : E => (1 + 2 * t / (‖y‖ ^ 2 + m₀)) • y := by
    funext y; unfold Φ F; rw [smul_smul, add_smul, one_smul]; ring_nf
  rw [hΦ_eq]
  refine hmul.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp only [Φ', add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, innerSL_apply_apply, id_eq]
  rw [neg_div, neg_mul, neg_smul, smul_smul, sub_eq_add_neg, add_comm]

private lemma Φ'_det (t : ℝ) (x : E) :
    (Φ' t x).det =
      (1 + 2 * t / (‖x‖ ^ 2 + m₀)) ^ 2 *
        (1 + 2 * t * (m₀ - ‖x‖ ^ 2) / (‖x‖ ^ 2 + m₀) ^ 2) := by
  have hm : 0 < m₀ := m₀_pos
  have hd : ‖x‖ ^ 2 + m₀ ≠ 0 := by positivity
  rw [clm_det_fin3, Matrix.det_fin_three]
  have hentry : ∀ i j : Fin 3, (Φ' t x (EuclideanSpace.single j (1 : ℝ))) i =
      (if i = j then (1 + 2 * t / (‖x‖ ^ 2 + m₀)) else 0) -
        (4 * t / (‖x‖ ^ 2 + m₀) ^ 2) * (x j * x i) := by
    intro i j
    simp only [Φ', sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [inner_fin3]
    fin_cases j <;> fin_cases i <;> simp
  simp only [Matrix.of_apply, hentry]
  rw [norm_sq_fin3]
  have hd' : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + m₀ ≠ 0 := by rw [← norm_sq_fin3]; exact hd
  simp only [Fin.isValue, ↓reduceIte,
    show ((0 : Fin 3) = 1) = False by decide,
    show ((0 : Fin 3) = 2) = False by decide,
    show ((1 : Fin 3) = 0) = False by decide,
    show ((1 : Fin 3) = 2) = False by decide,
    show ((2 : Fin 3) = 0) = False by decide,
    show ((2 : Fin 3) = 1) = False by decide]
  field_simp [hd']
  ring

private lemma Φ'_det_bound {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 100) (x : E) :
    |(Φ' t x).det| ≤ 1 + t * ψ ‖x‖ + 100 * t ^ 2 := by
  have hm : 0 < m₀ := m₀_pos
  have hm_gt : (1 / 2 : ℝ) < m₀ := by norm_num [m₀]
  set r : ℝ := ‖x‖
  set d : ℝ := r ^ 2 + m₀
  have hd_pos : 0 < d := by positivity
  have hd_gt : (1 / 2 : ℝ) < d := by dsimp [d]; nlinarith [sq_nonneg r]
  set a : ℝ := 2 / d
  set b : ℝ := 2 * (m₀ - r ^ 2) / d ^ 2
  have ha_nn : 0 ≤ a := by positivity
  have ha_le : a ≤ 4 := by
    dsimp [a]; rw [div_le_iff₀ hd_pos]; linarith
  have hb_abs : |b| ≤ 4 := by
    dsimp [b]
    rw [abs_div, abs_of_pos (sq_pos_of_pos hd_pos), div_le_iff₀ (sq_pos_of_pos hd_pos)]
    have h1 : |m₀ - r ^ 2| ≤ d := by
      rw [abs_le]; dsimp [d]; constructor <;> nlinarith [sq_nonneg r]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have h1bt : 0 < 1 + t * b := by
    have := (abs_le.mp hb_abs).1
    nlinarith
  have hdet_eq : (Φ' t x).det = (1 + t * a) ^ 2 * (1 + t * b) := by
    rw [Φ'_det]; dsimp [a, b, d, r]; ring
  have hdet_pos : 0 < (Φ' t x).det := by rw [hdet_eq]; positivity
  rw [abs_of_pos hdet_pos, hdet_eq]
  have hlin : 2 * a + b = ψ r := by
    dsimp [a, b, d, ψ]; field_simp [hd_pos.ne']; ring
  have hexp : (1 + t * a) ^ 2 * (1 + t * b) - (1 + t * ψ r) =
      t ^ 2 * (a ^ 2 + 2 * a * b + t * a ^ 2 * b) := by
    rw [← hlin]; ring
  have hb_le : b ≤ 4 := (abs_le.mp hb_abs).2
  have hquad : a ^ 2 + 2 * a * b + t * a ^ 2 * b ≤ 100 := by
    have ha2 : a ^ 2 ≤ 16 := by nlinarith
    have hab : 2 * a * b ≤ 32 := by nlinarith
    have ha2b : t * a ^ 2 * b ≤ 1 := by
      have h1 : a ^ 2 * b ≤ 64 := by nlinarith
      nlinarith
    linarith
  nlinarith [sq_nonneg t]

private lemma diam_le_one {K : Set E} (hK : IsConstantWidthOne K)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) : ‖x - y‖ ≤ 1 := by
  rcases hK with ⟨_, hcpt, _, hwidth⟩
  by_cases hxy : x = y
  · simp [hxy]
  · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    let u : E := ‖x - y‖⁻¹ • (x - y)
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hScpt : IsCompact ((fun z : E => inner ℝ u z) '' K) :=
      hcpt.image (continuous_const.inner continuous_id')
    have hle : inner ℝ u x ≤ sSup ((fun z : E => inner ℝ u z) '' K) :=
      le_csSup hScpt.bddAbove ⟨x, hx, rfl⟩
    have hge : sInf ((fun z : E => inner ℝ u z) '' K) ≤ inner ℝ u y :=
      csInf_le hScpt.bddBelow ⟨y, hy, rfl⟩
    have hdiff : inner ℝ u x - inner ℝ u y = ‖x - y‖ := by
      rw [← inner_sub_right]
      simp only [u, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [hpos.ne']
    linarith [hwidth u hu]

private lemma parallel_subset_Φ {K : Set E} (hK : IsConstantWidthOne K)
    (hsub : K ⊆ Metric.closedBall (0 : E) R₀)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 1000) :
    K + Metric.closedBall (0 : E) (t - 20 * t * Real.sqrt t) ⊆ Φ t '' K := by
  intro z hz
  rcases Set.mem_add.mp hz with ⟨p, hp, v, hv, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hv
  obtain ⟨w, hw_eq⟩ := (Φ_bijective ht0.le (by linarith)).2 (p + v)
  refine ⟨w, ?_, hw_eq⟩
  by_contra hw_not
  obtain ⟨f, α, hfw, hfb⟩ :=
    geometric_hahn_banach_point_closed hK.2.2.1 hK.2.1.isClosed hw_not
  let e₀ : E := -(InnerProductSpace.toDual ℝ E).symm f
  have he0_apply : ∀ y : E, inner ℝ e₀ y = -f y := fun y => by
    simp only [e₀, inner_neg_left, InnerProductSpace.toDual_symm_apply]
  have he0_ne : e₀ ≠ 0 := by
    intro h0
    have hlt : f w < f p := lt_trans hfw (hfb p hp)
    have h1 := he0_apply w
    have h2 := he0_apply p
    rw [h0, inner_zero_left] at h1 h2
    linarith
  have he0_pos : 0 < ‖e₀‖ := norm_pos_iff.mpr he0_ne
  let u : E := ‖e₀‖⁻¹ • e₀
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr he0_pos.le), inv_mul_cancel₀ he0_pos.ne']
  have hS_cpt : IsCompact ((fun y : E => inner ℝ u y) '' K) :=
    hK.2.1.image (continuous_const.inner continuous_id')
  have hS_ne : ((fun y : E => inner ℝ u y) '' K).Nonempty := hK.1.image _
  set h : ℝ := sSup ((fun y : E => inner ℝ u y) '' K)
  have hmax_lt : h < inner ℝ u w := by
    obtain ⟨pm, hpm, hpm_eq⟩ := hS_cpt.sSup_mem hS_ne
    have hpm_eq' : inner ℝ u pm = h := hpm_eq
    rw [← hpm_eq']
    simp only [u, real_inner_smul_left, he0_apply]
    have hlt : -f pm < -f w := neg_lt_neg (lt_trans hfw (hfb pm hpm))
    exact mul_lt_mul_of_pos_left hlt (inv_pos.mpr he0_pos)
  have hFw_norm : ‖F w‖ ≤ 2 := by
    unfold F
    rw [norm_smul, Real.norm_of_nonneg (by positivity [m₀_pos])]
    have hd : 0 < ‖w‖ ^ 2 + m₀ := by positivity [m₀_pos]
    rw [div_mul_eq_mul_div, div_le_iff₀ hd]
    have hm_gt : (1 / 2 : ℝ) < m₀ := by norm_num [m₀]
    nlinarith [sq_nonneg (‖w‖ - 1 / 2)]
  have hwp : ‖w - p‖ ≤ 3 * t := by
    have heq : w - p = v - t • F w := by
      have h1 : w + t • F w = p + v := hw_eq
      calc w - p = (w + t • F w) - t • F w - p := by abel
        _ = (p + v) - t • F w - p := by rw [h1]
        _ = v - t • F w := by abel
    rw [heq]
    have htri := norm_sub_le v (t • F w)
    rw [norm_smul, Real.norm_of_nonneg ht0.le] at htri
    have hsqt_nn : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
    nlinarith
  have hp_le_h : inner ℝ u p ≤ h := le_csSup hS_cpt.bddAbove ⟨p, hp, rfl⟩
  have hv_le : inner ℝ u v ≤ t - 20 * t * Real.sqrt t := by
    have hcs := real_inner_le_norm u v
    rw [hu, one_mul] at hcs
    linarith
  have hFw_lt : inner ℝ u (F w) < 1 - 20 * Real.sqrt t := by
    have h1 : inner ℝ u (w + t • F w) = inner ℝ u (p + v) := congrArg (inner ℝ u) hw_eq
    rw [inner_add_right, real_inner_smul_right, inner_add_right] at h1
    nlinarith
  have hp_gt : h - 3 * t < inner ℝ u p := by
    have h1 : inner ℝ u (w - p) ≤ ‖u‖ * ‖w - p‖ := real_inner_le_norm u (w - p)
    rw [inner_sub_right, hu, one_mul] at h1
    linarith
  obtain ⟨q, hq, hq_eq⟩ := hS_cpt.sInf_mem hS_ne
  have hwidth := hK.2.2.2 u hu
  have hq_val : inner ℝ u q = h - 1 := by
    have hq_eq' : inner ℝ u q = sInf ((fun y : E => inner ℝ u y) '' K) := hq_eq
    linarith
  have hpq_inner : 1 - 3 * t < inner ℝ u (p - q) := by
    rw [inner_sub_right]; linarith
  have hpq_norm : ‖p - q‖ ≤ 1 := diam_le_one hK hp hq
  have hpqu_sq : ‖(p - q) - u‖ ^ 2 < 6 * t := by
    rw [norm_sub_sq_real, hu, real_inner_comm u (p - q)]
    nlinarith [norm_nonneg (p - q)]
  have hpqu_le : ‖(p - q) - u‖ ≤ 3 * Real.sqrt t := by
    have h1 : ‖(p - q) - u‖ ^ 2 ≤ (3 * Real.sqrt t) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ht0.le]; linarith
    nlinarith [norm_nonneg ((p - q) - u), Real.sqrt_nonneg t]
  have hq_R0 : ‖q‖ ≤ R₀ := by
    have hm := hsub hq
    rwa [Metric.mem_closedBall, dist_zero_right] at hm
  have hsqt_le : Real.sqrt t ≤ 1 / 30 := by
    have : (Real.sqrt t) ^ 2 ≤ (1 / 30 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt ht0.le]; linarith
    nlinarith [Real.sqrt_nonneg t]
  have hwu : ‖w - u‖ ≤ R₀ + 4 * Real.sqrt t := by
    have hdecomp : w - u = (w - p) + ((p - q) - u) + q := by abel
    rw [hdecomp]
    have htri1 := norm_add_le ((w - p) + ((p - q) - u)) q
    have htri2 := norm_add_le (w - p) ((p - q) - u)
    have ht_le_sqt : 3 * t ≤ Real.sqrt t := by
      have hts : t = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt ht0.le).symm
      nlinarith only [hts, hsqt_le, Real.sqrt_nonneg t]
    linarith only [htri1, htri2, hwp, hpqu_le, hq_R0, ht_le_sqt]
  have hwu_sq : ‖w‖ ^ 2 - 2 * inner ℝ u w + 1 ≤ 1 - m₀ + 10 * Real.sqrt t := by
    have hexp : ‖w - u‖ ^ 2 = ‖w‖ ^ 2 - 2 * inner ℝ u w + 1 := by
      rw [norm_sub_sq_real, hu, real_inner_comm w u]; ring
    rw [← hexp]
    have hsq1 : ‖w - u‖ ^ 2 ≤ (R₀ + 4 * Real.sqrt t) ^ 2 := by
      nlinarith only [hwu, norm_nonneg (w - u), Real.sqrt_nonneg t,
        show (0 : ℝ) ≤ R₀ by norm_num [R₀]]
    have hsq2 : (R₀ + 4 * Real.sqrt t) ^ 2 ≤ 1 - m₀ + 10 * Real.sqrt t := by
      have hR : R₀ ^ 2 = 1 - m₀ := by linarith [R₀_sq_add_m₀]
      have hRval : R₀ = 597 / 1000 := rfl
      have hsqt_sq : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht0.le
      nlinarith only [hR, hRval, hsqt_sq, hsqt_le, ht1, Real.sqrt_nonneg t]
    linarith only [hsq1, hsq2]
  have hFw_ge : 1 - 20 * Real.sqrt t ≤ inner ℝ u (F w) := by
    unfold F
    rw [real_inner_smul_right]
    have hd : 0 < ‖w‖ ^ 2 + m₀ := by positivity [m₀_pos]
    have hm_gt : (1 / 2 : ℝ) < m₀ := by norm_num [m₀]
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    nlinarith only [hwu_sq, hm_gt, sq_nonneg ‖w‖, Real.sqrt_nonneg t]
  linarith only [hFw_lt, hFw_ge]

private lemma partA {K : Set E} (hK : IsConstantWidthOne K)
    (hsub : K ⊆ Metric.closedBall (0 : E) R₀)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 1000) :
    (volume (K + Metric.closedBall (0 : E) (t - 20 * t * Real.sqrt t))).toReal ≤
      (volume K).toReal + t * (∫ x in K, ψ ‖x‖) + 100 * t ^ 2 * (volume K).toReal := by
  have hK_meas : MeasurableSet K := hK.2.1.isClosed.measurableSet
  have hK_fin : volume K ≠ ⊤ := hK.2.1.measure_lt_top.ne
  have hΦ_vol : volume (Φ t '' K) = ∫⁻ x in K, ENNReal.ofReal |(Φ' t x).det| := by
    have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hK_meas
      (fun x _ => (Φ_hasFDerivAt t x).hasFDerivWithinAt)
      ((Φ_bijective ht0.le (by linarith)).1.injOn)
      (fun _ => (1 : ENNReal))
    simpa using h
  have hsub_vol : volume (K + Metric.closedBall (0 : E) (t - 20 * t * Real.sqrt t)) ≤
      volume (Φ t '' K) := measure_mono (parallel_subset_Φ hK hsub ht0 ht1)
  have hbound_le : ∫⁻ x in K, ENNReal.ofReal |(Φ' t x).det| ≤
      ∫⁻ x in K, ENNReal.ofReal (1 + t * ψ ‖x‖ + 100 * t ^ 2) := by
    refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal (Φ'_det_bound ht0.le (by linarith) x)
  have hcont_rhs : Continuous (fun x : E => 1 + t * ψ ‖x‖ + 100 * t ^ 2) := by
    have hψ : Continuous ψ := by
      unfold ψ
      refine Continuous.div ?_ ?_ fun r => by positivity [m₀_pos]
      · fun_prop
      · fun_prop
    exact (continuous_const.add (continuous_const.mul (hψ.comp continuous_norm))).add continuous_const
  have hint_rhs : IntegrableOn (fun x : E => 1 + t * ψ ‖x‖ + 100 * t ^ 2) K volume :=
    hcont_rhs.continuousOn.integrableOn_compact hK.2.1
  have hnn_rhs : ∀ x : E, 0 ≤ 1 + t * ψ ‖x‖ + 100 * t ^ 2 := fun x => by
    unfold ψ; positivity [m₀_pos]
  have hlint_eq : (∫⁻ x in K, ENNReal.ofReal (1 + t * ψ ‖x‖ + 100 * t ^ 2)) =
      ENNReal.ofReal (∫ x in K, (1 + t * ψ ‖x‖ + 100 * t ^ 2)) :=
    (ofReal_integral_eq_lintegral_ofReal hint_rhs (Filter.Eventually.of_forall hnn_rhs)).symm
  have hle_enn : volume (K + Metric.closedBall (0 : E) (t - 20 * t * Real.sqrt t)) ≤
      ENNReal.ofReal (∫ x in K, (1 + t * ψ ‖x‖ + 100 * t ^ 2)) := by
    calc volume (K + Metric.closedBall (0 : E) (t - 20 * t * Real.sqrt t))
        ≤ volume (Φ t '' K) := hsub_vol
      _ = ∫⁻ x in K, ENNReal.ofReal |(Φ' t x).det| := hΦ_vol
      _ ≤ ∫⁻ x in K, ENNReal.ofReal (1 + t * ψ ‖x‖ + 100 * t ^ 2) := hbound_le
      _ = ENNReal.ofReal (∫ x in K, (1 + t * ψ ‖x‖ + 100 * t ^ 2)) := hlint_eq
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
  rw [ENNReal.toReal_ofReal (integral_nonneg hnn_rhs)] at htoReal
  have hψ_cont : Continuous (fun x : E => ψ ‖x‖) := by
    have hψ : Continuous ψ := by
      unfold ψ
      refine Continuous.div ?_ ?_ fun r => by positivity [m₀_pos]
      · fun_prop
      · fun_prop
    exact hψ.comp continuous_norm
  have hψ_int : IntegrableOn (fun x : E => ψ ‖x‖) K volume :=
    hψ_cont.continuousOn.integrableOn_compact hK.2.1
  have h1_int : IntegrableOn (fun _ : E => (1 : ℝ)) K volume := integrableOn_const hK_fin
  have h2_int : IntegrableOn (fun _ : E => (100 * t ^ 2 : ℝ)) K volume := integrableOn_const hK_fin
  have h12 : IntegrableOn (fun x : E => 1 + t * ψ ‖x‖) K volume :=
    h1_int.add (hψ_int.const_mul t)
  have hsplit : ∫ x in K, (1 + t * ψ ‖x‖ + 100 * t ^ 2) =
      (volume K).toReal + t * (∫ x in K, ψ ‖x‖) + 100 * t ^ 2 * (volume K).toReal := by
    rw [integral_add h12 h2_int,
      integral_add h1_int (hψ_int.const_mul t), integral_const_mul,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, Measure.real]
    ring
  linarith



private noncomputable def supp (K : Set E) (x : E) : ℝ :=
  sSup ((fun y : E => inner ℝ x y) '' K)

private lemma supp_attained {K : Set E} (hne : K.Nonempty) (hcpt : IsCompact K) (x : E) :
    ∃ y ∈ K, inner ℝ x y = supp K x := by
  have hS_cpt : IsCompact ((fun y : E => inner ℝ x y) '' K) :=
    hcpt.image (continuous_const.inner continuous_id')
  exact hS_cpt.sSup_mem (hne.image _)

private lemma inner_le_supp {K : Set E} (hcpt : IsCompact K) {x y : E} (hy : y ∈ K) :
    inner ℝ x y ≤ supp K x :=
  le_csSup (hcpt.image (continuous_const.inner continuous_id')).bddAbove ⟨y, hy, rfl⟩

private lemma supp_le {K : Set E} (hne : K.Nonempty) {x : E} {c : ℝ}
    (h : ∀ y ∈ K, inner ℝ x y ≤ c) : supp K x ≤ c := by
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact h y hy

private lemma supp_zero {K : Set E} (hne : K.Nonempty) (hcpt : IsCompact K) :
    supp K 0 = 0 := by
  obtain ⟨y, hy, hy_eq⟩ := supp_attained hne hcpt 0
  rw [← hy_eq, inner_zero_left]

private lemma supp_smul {K : Set E} (hne : K.Nonempty) (hcpt : IsCompact K)
    {t : ℝ} (ht : 0 ≤ t) (x : E) : supp K (t • x) = t * supp K x := by
  apply le_antisymm
  · refine supp_le hne fun y hy => ?_
    rw [real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (inner_le_supp hcpt hy) ht
  · obtain ⟨y, hy, hy_eq⟩ := supp_attained hne hcpt x
    rw [← hy_eq, ← real_inner_smul_left]
    exact inner_le_supp hcpt hy

private lemma supp_add_le {K : Set E} (hne : K.Nonempty) (hcpt : IsCompact K) (x y : E) :
    supp K (x + y) ≤ supp K x + supp K y := by
  refine supp_le hne fun z hz => ?_
  rw [inner_add_left]
  exact add_le_add (inner_le_supp hcpt hz) (inner_le_supp hcpt hz)

private lemma supp_width {K : Set E} (hK : IsConstantWidthOne K) (x : E) :
    supp K x + supp K (-x) = ‖x‖ := by
  by_cases hx : x = 0
  · subst hx; simp [supp_zero hK.1 hK.2.1]
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : E := ‖x‖⁻¹ • x
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hxu : x = ‖x‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hpos.ne']
    have hneg_u : supp K (-u) = -sInf ((fun y : E => inner ℝ u y) '' K) := by
      have hS_cpt : IsCompact ((fun y : E => inner ℝ u y) '' K) :=
        hK.2.1.image (continuous_const.inner continuous_id')
      apply le_antisymm
      · refine supp_le hK.1 fun y hy => ?_
        rw [inner_neg_left]
        linarith [csInf_le hS_cpt.bddBelow ⟨y, hy, rfl⟩]
      · obtain ⟨y, hy, hy_eq⟩ := hS_cpt.sInf_mem (hK.1.image _)
        have hy_eq' : inner ℝ u y = sInf ((fun z : E => inner ℝ u z) '' K) := hy_eq
        have hle := inner_le_supp hK.2.1 (x := -u) hy
        rw [inner_neg_left, hy_eq'] at hle
        linarith
    have hw := hK.2.2.2 u hu
    have h1 : supp K u + supp K (-u) = 1 := by unfold supp at hneg_u ⊢; linarith
    have hnegx : -x = ‖x‖ • (-u) := by rw [smul_neg]; exact congrArg Neg.neg hxu
    calc supp K x + supp K (-x)
        = supp K (‖x‖ • u) + supp K (‖x‖ • (-u)) := by rw [hnegx]; conv_lhs => arg 1; rw [hxu]
      _ = ‖x‖ * supp K u + ‖x‖ * supp K (-u) := by
          rw [supp_smul hK.1 hK.2.1 hpos.le, supp_smul hK.1 hK.2.1 hpos.le]
      _ = ‖x‖ * (supp K u + supp K (-u)) := by ring
      _ = ‖x‖ := by rw [h1, mul_one]

private lemma supp_abs_le {K : Set E} (hne : K.Nonempty) (hcpt : IsCompact K)
    (hsub : K ⊆ Metric.closedBall (0 : E) R₀) (x : E) : |supp K x| ≤ R₀ * ‖x‖ := by
  obtain ⟨y, hy, hy_eq⟩ := supp_attained hne hcpt x
  rw [← hy_eq]
  have hyR : ‖y‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hsub hy
  calc |inner ℝ x y| ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y
    _ ≤ ‖x‖ * R₀ := mul_le_mul_of_nonneg_left hyR (norm_nonneg x)
    _ = R₀ * ‖x‖ := mul_comm _ _

private lemma supp_lip {K : Set E} (hne : K.Nonempty) (hcpt : IsCompact K)
    (hsub : K ⊆ Metric.closedBall (0 : E) R₀) (x y : E) :
    |supp K x - supp K y| ≤ R₀ * ‖x - y‖ := by
  rw [abs_le]
  have h1 : supp K x ≤ supp K y + R₀ * ‖x - y‖ := by
    have ha := supp_add_le hne hcpt y (x - y)
    rw [add_sub_cancel] at ha
    have hb := (abs_le.mp (supp_abs_le hne hcpt hsub (x - y))).2
    linarith
  have h2 : supp K y ≤ supp K x + R₀ * ‖x - y‖ := by
    have ha := supp_add_le hne hcpt x (y - x)
    rw [add_sub_cancel] at ha
    have hb := (abs_le.mp (supp_abs_le hne hcpt hsub (y - x))).2
    rw [norm_sub_rev] at hb
    linarith
  constructor <;> linarith

private lemma supp_continuous {K : Set E} (hne : K.Nonempty) (hcpt : IsCompact K)
    (hsub : K ⊆ Metric.closedBall (0 : E) R₀) : Continuous (supp K) := by
  rw [Metric.continuous_iff]
  intro x δ hδ
  refine ⟨δ / (R₀ + 1), div_pos hδ (by norm_num [R₀]), fun y hy => ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hy
  have hlip := supp_lip hne hcpt hsub y x
  have hR0 : 0 < R₀ := by norm_num [R₀]
  have hR1 : 0 < R₀ + 1 := by linarith
  have h1 : R₀ * ‖y - x‖ < R₀ * (δ / (R₀ + 1)) := mul_lt_mul_of_pos_left hy hR0
  have h2 : R₀ * (δ / (R₀ + 1)) < δ := by
    rw [mul_div_assoc', div_lt_iff₀ hR1]; nlinarith
  linarith

private def p3 (s : ℝ) : ℝ := (max 0 s) ^ 3
private def p2 (s : ℝ) : ℝ := 3 * (max 0 s) ^ 2
private def p1 (s : ℝ) : ℝ := 6 * max 0 s

private lemma p3_hasDerivAt (s : ℝ) : HasDerivAt p3 (p2 s) s := by
  rcases lt_trichotomy s 0 with hlt | rfl | hgt
  · have hev : p3 =ᶠ[nhds s] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      simp [p3, max_eq_left (le_of_lt (Set.mem_Iio.mp ht))]
    have h0 : p2 s = 0 := by simp [p2, max_eq_left hlt.le]
    rw [h0]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have h0 : p3 0 = 0 := by simp [p3]
    have h2 : p2 0 = 0 := by simp [p2]
    rw [h0, h2]
    refine squeeze_zero_norm (a := fun t : ℝ => t ^ 2) (fun t => ?_) ?_
    · by_cases ht : t = 0
      · simp [ht, p3]
      · simp only [zero_add, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
        by_cases hpos : 0 ≤ t
        · rw [p3, max_eq_right hpos, abs_pow, abs_of_nonneg hpos]
          field_simp [ht]; ring_nf; exact le_rfl
        · rw [p3, max_eq_left (le_of_not_ge hpos)]
          simp [sq_nonneg t]
    · exact ((continuous_pow 2).tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds).trans (by norm_num)
  · have hev : p3 =ᶠ[nhds s] fun t => t ^ 3 := by
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      simp [p3, max_eq_right (le_of_lt (Set.mem_Ioi.mp ht))]
    have h2 : p2 s = 3 * s ^ 2 := by simp [p2, max_eq_right hgt.le]
    rw [h2]
    exact ((hasDerivAt_pow 3 s).congr_deriv (by ring)).congr_of_eventuallyEq hev

private lemma p2_hasDerivAt (s : ℝ) : HasDerivAt p2 (p1 s) s := by
  rcases lt_trichotomy s 0 with hlt | rfl | hgt
  · have hev : p2 =ᶠ[nhds s] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      simp [p2, max_eq_left (le_of_lt (Set.mem_Iio.mp ht))]
    have h1 : p1 s = 0 := by simp [p1, max_eq_left hlt.le]
    rw [h1]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have h0 : p2 0 = 0 := by simp [p2]
    have h1 : p1 0 = 0 := by simp [p1]
    rw [h0, h1]
    refine squeeze_zero_norm (a := fun t : ℝ => 3 * |t|) (fun t => ?_) ?_
    · by_cases ht : t = 0
      · simp [ht, p2]
      · simp only [zero_add, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
        by_cases hpos : 0 ≤ t
        · rw [p2, max_eq_right hpos, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
            abs_pow, abs_of_nonneg hpos]
          field_simp [ht]; ring_nf; exact le_rfl
        · rw [p2, max_eq_left (le_of_not_ge hpos)]
          simp [abs_nonneg t]
    · have hc : Continuous fun t : ℝ => (3 : ℝ) * |t| := continuous_const.mul continuous_abs
      have ht0 := hc.tendsto (0 : ℝ)
      simp only [abs_zero, mul_zero] at ht0
      exact ht0.mono_left nhdsWithin_le_nhds
  · have hev : p2 =ᶠ[nhds s] fun t => 3 * t ^ 2 := by
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      simp [p2, max_eq_right (le_of_lt (Set.mem_Ioi.mp ht))]
    have h1 : p1 s = 6 * s := by simp [p1, max_eq_right hgt.le]
    rw [h1]
    exact (((hasDerivAt_pow 2 s).const_mul 3).congr_deriv (by ring)).congr_of_eventuallyEq hev

private lemma p1_continuous : Continuous p1 :=
  continuous_const.mul (continuous_const.max continuous_id)

private noncomputable def ρ (ε : ℝ) (y : E) : ℝ := p3 (ε ^ 2 - ‖y‖ ^ 2)

private noncomputable def ρ_grad (ε : ℝ) (y : E) : E :=
  (-2 * p2 (ε ^ 2 - ‖y‖ ^ 2)) • y

private noncomputable def ρ_hess (ε : ℝ) (y : E) : E →L[ℝ] E :=
  (-2 * p2 (ε ^ 2 - ‖y‖ ^ 2)) • ContinuousLinearMap.id ℝ E +
    (4 * p1 (ε ^ 2 - ‖y‖ ^ 2)) • (innerSL ℝ y).smulRight y

private lemma hasFDerivAt_norm_sq_E (x : E) :
    HasFDerivAt (fun y : E => ‖y‖ ^ 2) (2 • innerSL ℝ x) x := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) x).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) x)
  have heq : (fun y : E => ‖y‖ ^ 2) = fun y : E => inner ℝ (id y) (id y) := by
    funext y; exact (real_inner_self_eq_norm_sq y).symm
  rw [heq]
  refine h.congr_fderiv ?_
  ext v
  simp [two_smul, real_inner_comm]

private lemma ρ_hasFDerivAt (ε : ℝ) (y : E) :
    HasFDerivAt (ρ ε) (innerSL ℝ (ρ_grad ε y)) y := by
  have hsub : HasFDerivAt (fun z : E => ε ^ 2 - ‖z‖ ^ 2) (-(2 • innerSL ℝ y)) y :=
    (hasFDerivAt_const (ε ^ 2) y).sub (hasFDerivAt_norm_sq_E y) |>.congr_fderiv (by simp)
  have hcomp := (p3_hasDerivAt (ε ^ 2 - ‖y‖ ^ 2)).hasFDerivAt.comp y hsub
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ρ_grad, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    neg_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_smul_left]
  ring

private lemma ρ_grad_hasFDerivAt (ε : ℝ) (y : E) :
    HasFDerivAt (ρ_grad ε) (ρ_hess ε y) y := by
  have hsub : HasFDerivAt (fun z : E => ε ^ 2 - ‖z‖ ^ 2) (-(2 • innerSL ℝ y)) y :=
    (hasFDerivAt_const (ε ^ 2) y).sub (hasFDerivAt_norm_sq_E y) |>.congr_fderiv (by simp)
  have hp2 := ((p2_hasDerivAt (ε ^ 2 - ‖y‖ ^ 2)).hasFDerivAt.comp y hsub).const_mul (-2)
  have hmul := hp2.smul (hasFDerivAt_id (𝕜 := ℝ) y)
  refine hmul.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  ext i
  simp only [ρ_hess, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, neg_apply, innerSL_apply_apply, smul_eq_mul, id_eq,
    Function.comp_apply, PiLp.add_apply, PiLp.smul_apply]
  ring

private lemma ρ_nonneg (ε : ℝ) (y : E) : 0 ≤ ρ ε y := by
  unfold ρ p3; positivity

private lemma ρ_eq_zero_of_le {ε : ℝ} (hε : 0 ≤ ε) {y : E} (hy : ε ≤ ‖y‖) : ρ ε y = 0 := by
  unfold ρ p3
  have hle : ε ^ 2 - ‖y‖ ^ 2 ≤ 0 := by nlinarith
  simp [max_eq_left hle]

private lemma ρ_grad_eq_zero_of_le {ε : ℝ} (hε : 0 ≤ ε) {y : E} (hy : ε ≤ ‖y‖) :
    ρ_grad ε y = 0 := by
  unfold ρ_grad p2
  have hle : ε ^ 2 - ‖y‖ ^ 2 ≤ 0 := by nlinarith
  simp [max_eq_left hle]

private lemma ρ_hess_eq_zero_of_le {ε : ℝ} (hε : 0 ≤ ε) {y : E} (hy : ε ≤ ‖y‖) :
    ρ_hess ε y = 0 := by
  unfold ρ_hess p2 p1
  have hle : ε ^ 2 - ‖y‖ ^ 2 ≤ 0 := by nlinarith
  rw [max_eq_left hle]
  apply ContinuousLinearMap.ext
  intro v
  simp

private lemma ρ_continuous (ε : ℝ) : Continuous (ρ ε) :=
  ((continuous_const.max (continuous_const.sub (continuous_norm.pow 2))).pow 3)

private lemma ρ_grad_continuous (ε : ℝ) : Continuous (ρ_grad ε) := by
  unfold ρ_grad p2
  have hsc : Continuous fun y : E => (-2 : ℝ) * ((3 : ℝ) * max 0 (ε ^ 2 - ‖y‖ ^ 2) ^ 2) :=
    continuous_const.mul (continuous_const.mul
      ((continuous_const.max (continuous_const.sub (continuous_norm.pow 2))).pow 2))
  exact hsc.smul continuous_id

private lemma ρ_hess_continuous (ε : ℝ) : Continuous (ρ_hess ε) := by
  unfold ρ_hess p2 p1
  have h1 : Continuous fun y : E => ((-2 : ℝ) * ((3 : ℝ) * max 0 (ε ^ 2 - ‖y‖ ^ 2) ^ 2)) •
      ContinuousLinearMap.id ℝ E :=
    (continuous_const.mul (continuous_const.mul ((continuous_const.max
      (continuous_const.sub (continuous_norm.pow 2))).pow 2))).smul continuous_const
  have h2 : Continuous fun y : E => ((4 : ℝ) * ((6 : ℝ) * max 0 (ε ^ 2 - ‖y‖ ^ 2))) •
      (innerSL ℝ y).smulRight y := by
    have hsc : Continuous fun y : E => ((4 : ℝ) * ((6 : ℝ) * max 0 (ε ^ 2 - ‖y‖ ^ 2))) :=
      continuous_const.mul (continuous_const.mul
        (continuous_const.max (continuous_const.sub (continuous_norm.pow 2))))
    have hbil : Continuous fun y : E => (innerSL ℝ y).smulRight y :=
      (ContinuousLinearMap.smulRightL ℝ E E).continuous₂.comp
        ((innerSL ℝ).continuous.prodMk continuous_id)
    exact hsc.smul hbil
  exact h1.add h2

private lemma ρ_integrable {ε : ℝ} (hε : 0 < ε) : Integrable (ρ ε) volume := by
  refine (ρ_continuous ε).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) ε) fun y hy => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  exact hy (ρ_eq_zero_of_le hε.le (le_of_not_ge hlt))

private lemma ρ_integral_pos {ε : ℝ} (hε : 0 < ε) : 0 < ∫ y : E, ρ ε y := by
  let B : Set E := Metric.closedBall (0 : E) (ε / 2)
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hB_fin : volume B ≠ ⊤ := (isCompact_closedBall (0 : E) (ε / 2)).measure_lt_top.ne
  have hc_pos : 0 < (3 / 4 * ε ^ 2) ^ 3 := by positivity
  have hle_on : ∀ y ∈ B, (3 / 4 * ε ^ 2) ^ 3 ≤ ρ ε y := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    unfold ρ p3
    have h1 : 3 / 4 * ε ^ 2 ≤ ε ^ 2 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
    have h2 : 3 / 4 * ε ^ 2 ≤ max 0 (ε ^ 2 - ‖y‖ ^ 2) := le_max_of_le_right h1
    gcongr
  have hvol_pos : 0 < (volume B).toReal := by
    dsimp [B]
    rw [EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by positivity)]
    positivity
  have h1 : (3 / 4 * ε ^ 2) ^ 3 * (volume B).toReal ≤ ∫ y in B, ρ ε y := by
    have hconst : ∫ _y in B, ((3 / 4 * ε ^ 2) ^ 3 : ℝ) = (3 / 4 * ε ^ 2) ^ 3 * (volume B).toReal := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
    rw [← hconst]
    exact setIntegral_mono_on (integrableOn_const hB_fin) (ρ_integrable hε).integrableOn hB_meas hle_on
  have h2 : ∫ y in B, ρ ε y ≤ ∫ y : E, ρ ε y :=
    setIntegral_le_integral (ρ_integrable hε) (Filter.Eventually.of_forall (ρ_nonneg ε))
  nlinarith

private noncomputable def η (ε : ℝ) (y : E) : ℝ := (∫ z : E, ρ ε z)⁻¹ * ρ ε y
private noncomputable def η_grad (ε : ℝ) (y : E) : E := (∫ z : E, ρ ε z)⁻¹ • ρ_grad ε y
private noncomputable def η_hess (ε : ℝ) (y : E) : E →L[ℝ] E := (∫ z : E, ρ ε z)⁻¹ • ρ_hess ε y

private lemma η_integral_one {ε : ℝ} (hε : 0 < ε) : ∫ y : E, η ε y = 1 := by
  unfold η
  rw [integral_const_mul, inv_mul_cancel₀ (ρ_integral_pos hε).ne']

private lemma η_nonneg {ε : ℝ} (hε : 0 < ε) (y : E) : 0 ≤ η ε y :=
  mul_nonneg (inv_nonneg.mpr (ρ_integral_pos hε).le) (ρ_nonneg ε y)

private lemma η_eq_zero_of_le {ε : ℝ} (hε : 0 < ε) {y : E} (hy : ε ≤ ‖y‖) : η ε y = 0 := by
  unfold η; rw [ρ_eq_zero_of_le hε.le hy, mul_zero]

private lemma η_hasFDerivAt (ε : ℝ) (y : E) :
    HasFDerivAt (η ε) (innerSL ℝ (η_grad ε y)) y := by
  have h := (ρ_hasFDerivAt ε y).const_mul (∫ z : E, ρ ε z)⁻¹
  refine h.congr_fderiv ?_
  ext v
  simp [η_grad]

private lemma η_grad_hasFDerivAt (ε : ℝ) (y : E) :
    HasFDerivAt (η_grad ε) (η_hess ε y) y :=
  (ρ_grad_hasFDerivAt ε y).const_smul (∫ z : E, ρ ε z)⁻¹

private lemma exists_linearIsometry_map_unit (u : E) (hu : ‖u‖ = 1) :
    ∃ g : E ≃ₗᵢ[ℝ] E, g (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = u := by
  let e0 : E := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have he0 : ‖e0‖ = 1 := by simp [e0]
  by_cases h : u = e0
  · exact ⟨LinearIsometryEquiv.refl ℝ E, h.symm⟩
  · let w : E := u - e0
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr h
    have hw_sq : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    let L : E →ₗ[ℝ] E :=
      LinearMap.id - ((2 / ‖w‖ ^ 2) • (innerSL ℝ w).toLinearMap).smulRight w
    have hL_apply : ∀ x : E, L x = x - (2 * inner ℝ w x / ‖w‖ ^ 2) • w := by
      intro x
      simp only [L, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
        LinearMap.smul_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply, smul_eq_mul]
      rw [mul_div_right_comm]
    have hL_inv : ∀ x : E, L (L x) = x := by
      intro x
      rw [hL_apply, hL_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hcoef : 2 * (inner ℝ w x - 2 * inner ℝ w x / ‖w‖ ^ 2 * ‖w‖ ^ 2) / ‖w‖ ^ 2 =
          -(2 * inner ℝ w x / ‖w‖ ^ 2) := by
        field_simp [hw_sq.ne']; ring
      rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hL_norm : ∀ x : E, ‖L x‖ = ‖x‖ := by
      intro x
      have hsq : ‖L x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [hL_apply, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          real_inner_smul_right, real_inner_comm x w]
        field_simp [hw_sq.ne']; ring
      nlinarith [norm_nonneg (L x), norm_nonneg x]
    let eL : E ≃ₗ[ℝ] E := LinearEquiv.ofLinearMap L L
      (LinearMap.ext hL_inv) (LinearMap.ext hL_inv)
    let g : E ≃ₗᵢ[ℝ] E := { eL with norm_map' := hL_norm }
    refine ⟨g, ?_⟩
    change L e0 = u
    rw [hL_apply]
    have hdot : 2 * inner ℝ w e0 = -‖w‖ ^ 2 := by
      have h1 : ‖u‖ ^ 2 = ‖e0‖ ^ 2 := by rw [hu, he0]
      have h2 : ‖w‖ ^ 2 = ‖u‖ ^ 2 - 2 * inner ℝ u e0 + ‖e0‖ ^ 2 := norm_sub_sq_real u e0
      have h3 : inner ℝ w e0 = inner ℝ u e0 - ‖e0‖ ^ 2 := by
        dsimp [w]; rw [inner_sub_left, real_inner_self_eq_norm_sq]
      linarith
    rw [hdot, neg_div, div_self hw_sq.ne', neg_one_smul, sub_neg_eq_add]
    dsimp [w]; abel

private noncomputable def G (K : Set E) (ε : ℝ) (x : E) : ℝ :=
  ∫ y : E, supp K (x + y) * η ε y

private noncomputable def G_grad (K : Set E) (ε : ℝ) (x : E) : E :=
  - ∫ w : E, supp K w • η_grad ε (w - x)

private noncomputable def G_hess (K : Set E) (ε : ℝ) (x : E) : E →L[ℝ] E :=
  ∫ w : E, supp K w • η_hess ε (w - x)

private lemma G_eq_conv (K : Set E) (ε : ℝ) (x : E) :
    G K ε x = ∫ w : E, supp K w * η ε (w - x) := by
  calc G K ε x = ∫ y : E, supp K (y + x) * η ε y := by
        unfold G; congr 1; funext y; rw [add_comm]
    _ = ∫ w : E, supp K w * η ε (w - x) := by
        rw [← integral_add_right_eq_self (μ := volume) (fun w : E => supp K w * η ε (w - x)) x]
        congr 1; funext y; rw [add_sub_cancel_right]

private lemma η_grad_continuous (ε : ℝ) : Continuous (η_grad ε) := by
  unfold η_grad
  exact (continuous_const (y := (∫ z : E, ρ ε z)⁻¹)).smul (ρ_grad_continuous ε)

private lemma η_hess_continuous (ε : ℝ) : Continuous (η_hess ε) := by
  unfold η_hess
  exact (continuous_const (y := (∫ z : E, ρ ε z)⁻¹)).smul (ρ_hess_continuous ε)

private lemma G_hasFDerivAt {K : Set E} (hne : K.Nonempty) (hcpt : IsCompact K)
    (hsub : K ⊆ Metric.closedBall (0 : E) R₀) {ε : ℝ} (hε : 0 < ε) (x₀ : E) :
    HasFDerivAt (G K ε) (innerSL ℝ (G_grad K ε x₀)) x₀ := by
  have hsupp_cont : Continuous (supp K) := supp_continuous hne hcpt hsub
  let Ff : E → E → ℝ := fun x w => supp K w * η ε (w - x)
  let Ff' : E → E → E →L[ℝ] ℝ := fun x w => -(supp K w • innerSL ℝ (η_grad ε (w - x)))
  let B : Set E := Metric.closedBall x₀ (1 + ε)
  have hB_cpt : IsCompact B := isCompact_closedBall x₀ (1 + ε)
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hcont_norm : Continuous (fun p : E × E => ‖Ff' p.1 p.2‖) := by
    have h1 : Continuous (fun p : E × E => supp K p.2) := hsupp_cont.comp continuous_snd
    have h2 : Continuous (fun p : E × E => η_grad ε (p.2 - p.1)) :=
      (η_grad_continuous ε).comp (continuous_snd.sub continuous_fst)
    exact ((h1.smul ((innerSL ℝ).continuous.comp h2)).neg).norm
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ 1 |>.prod hB_cpt).bddAbove_image hcont_norm.continuousOn
  let bound : E → ℝ := Set.indicator B (fun _ => max M 0)
  have hbound_int : Integrable bound volume :=
    (integrableOn_const hB_cpt.measure_lt_top.ne).integrable_indicator hB_meas
  have hderiv : ∀ x w : E, HasFDerivAt (fun z => Ff z w) (Ff' x w) x := by
    intro x w
    have hsub_d : HasFDerivAt (fun z : E => w - z) (-ContinuousLinearMap.id ℝ E) x :=
      ((hasFDerivAt_const w x).sub (hasFDerivAt_id (𝕜 := ℝ) x)).congr_fderiv (by simp)
    have hη_d := (η_hasFDerivAt ε (w - x)).comp x hsub_d
    have hmul := hη_d.const_mul (supp K w)
    refine hmul.congr_fderiv ?_
    ext v
    simp [Ff', innerSL_apply_apply]
  have hle : ∀ w : E, ∀ x ∈ Metric.ball x₀ 1, ‖Ff' x w‖ ≤ bound w := by
    intro w x hx
    have hx_cb : x ∈ Metric.closedBall x₀ 1 := Metric.ball_subset_closedBall hx
    by_cases hw : w ∈ B
    · simp only [bound, Set.indicator_of_mem hw]
      exact (hM ⟨(x, w), ⟨hx_cb, hw⟩, rfl⟩).trans (le_max_left _ _)
    · simp only [bound, Set.indicator_of_notMem hw]
      have hgt : ε ≤ ‖w - x‖ := by
        rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hw
        rw [Metric.mem_ball, dist_eq_norm] at hx
        have htri : ‖w - x₀‖ ≤ ‖w - x‖ + ‖x - x₀‖ := by
          have : w - x₀ = (w - x) + (x - x₀) := by abel
          rw [this]; exact norm_add_le _ _
        linarith
      have hzero : η_grad ε (w - x) = 0 := by
        unfold η_grad; rw [ρ_grad_eq_zero_of_le hε.le hgt, smul_zero]
      simp [Ff', hzero]
  have hFf_int : ∀ x : E, Integrable (Ff x) volume := fun x => by
    have hcont : Continuous (Ff x) :=
      hsupp_cont.mul ((continuous_const.mul (ρ_continuous ε)).comp (continuous_id.sub continuous_const))
    refine hcont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x ε) fun w hw => ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    by_contra hlt
    have h0 : η ε (w - x) = 0 := η_eq_zero_of_le hε (le_of_not_ge hlt)
    exact hw (by simp [Ff, h0])
  have hFf'_cont : Continuous (Ff' x₀) := by
    have h2 : Continuous (fun w : E => η_grad ε (w - x₀)) :=
      (η_grad_continuous ε).comp (continuous_id.sub continuous_const)
    exact (hsupp_cont.smul ((innerSL ℝ).continuous.comp h2)).neg
  have hres := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x₀ zero_lt_one)
    (Filter.Eventually.of_forall fun x => (hFf_int x).aestronglyMeasurable)
    (hFf_int x₀)
    hFf'_cont.aestronglyMeasurable
    (Filter.Eventually.of_forall hle)
    hbound_int
    (Filter.Eventually.of_forall fun w x _ => hderiv x w)
  have hGfun : (fun x : E => ∫ w : E, Ff x w) = G K ε := by
    funext x; exact (G_eq_conv K ε x).symm
  rw [hGfun] at hres
  refine hres.congr_fderiv ?_
  have hvec_int : Integrable (fun w : E => supp K w • η_grad ε (w - x₀)) volume := by
    have hcont : Continuous (fun w : E => supp K w • η_grad ε (w - x₀)) :=
      hsupp_cont.smul ((η_grad_continuous ε).comp (continuous_id.sub continuous_const))
    refine hcont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ ε) fun w hw => ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    by_contra hlt
    have h0 : η_grad ε (w - x₀) = 0 := by
      unfold η_grad; rw [ρ_grad_eq_zero_of_le hε.le (le_of_not_ge hlt), smul_zero]
    exact hw (by simp [h0])
  have hL : (∫ w : E, Ff' x₀ w) = -((innerSL ℝ) (∫ w : E, supp K w • η_grad ε (w - x₀))) := by
    have h1 : (fun w : E => Ff' x₀ w) = fun w => -((innerSL ℝ) (supp K w • η_grad ε (w - x₀))) := by
      funext w; simp [Ff', map_smul]
    rw [h1, integral_neg, (innerSL ℝ).integral_comp_comm hvec_int]
  rw [hL, G_grad, map_neg]

private lemma G_grad_hasFDerivAt {K : Set E} (hne : K.Nonempty) (hcpt : IsCompact K)
    (hsub : K ⊆ Metric.closedBall (0 : E) R₀) {ε : ℝ} (hε : 0 < ε) (x₀ : E) :
    HasFDerivAt (G_grad K ε) (G_hess K ε x₀) x₀ := by
  have hsupp_cont : Continuous (supp K) := supp_continuous hne hcpt hsub
  let Ff : E → E → E := fun x w => -(supp K w • η_grad ε (w - x))
  let Ff' : E → E → E →L[ℝ] E := fun x w => supp K w • η_hess ε (w - x)
  let B : Set E := Metric.closedBall x₀ (1 + ε)
  have hB_cpt : IsCompact B := isCompact_closedBall x₀ (1 + ε)
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hcont_norm : Continuous (fun p : E × E => ‖Ff' p.1 p.2‖) := by
    have h1 : Continuous (fun p : E × E => supp K p.2) := hsupp_cont.comp continuous_snd
    have h2 : Continuous (fun p : E × E => η_hess ε (p.2 - p.1)) :=
      (η_hess_continuous ε).comp (continuous_snd.sub continuous_fst)
    exact (h1.smul h2).norm
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ 1 |>.prod hB_cpt).bddAbove_image hcont_norm.continuousOn
  let bound : E → ℝ := Set.indicator B (fun _ => max M 0)
  have hbound_int : Integrable bound volume :=
    (integrableOn_const hB_cpt.measure_lt_top.ne).integrable_indicator hB_meas
  have hderiv : ∀ x w : E, HasFDerivAt (fun z => Ff z w) (Ff' x w) x := by
    intro x w
    have hsub_d : HasFDerivAt (fun z : E => w - z) (-ContinuousLinearMap.id ℝ E) x :=
      ((hasFDerivAt_const w x).sub (hasFDerivAt_id (𝕜 := ℝ) x)).congr_fderiv (by simp)
    have hη_d := (η_grad_hasFDerivAt ε (w - x)).comp x hsub_d
    have hmul := (hη_d.const_smul (supp K w)).neg
    refine hmul.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    simp [Ff']
  have hle : ∀ w : E, ∀ x ∈ Metric.ball x₀ 1, ‖Ff' x w‖ ≤ bound w := by
    intro w x hx
    have hx_cb : x ∈ Metric.closedBall x₀ 1 := Metric.ball_subset_closedBall hx
    by_cases hw : w ∈ B
    · simp only [bound, Set.indicator_of_mem hw]
      exact (hM ⟨(x, w), ⟨hx_cb, hw⟩, rfl⟩).trans (le_max_left _ _)
    · simp only [bound, Set.indicator_of_notMem hw]
      have hgt : ε ≤ ‖w - x‖ := by
        rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hw
        rw [Metric.mem_ball, dist_eq_norm] at hx
        have htri : ‖w - x₀‖ ≤ ‖w - x‖ + ‖x - x₀‖ := by
          have : w - x₀ = (w - x) + (x - x₀) := by abel
          rw [this]; exact norm_add_le _ _
        linarith
      have hzero : η_hess ε (w - x) = 0 := by
        unfold η_hess
        rw [ρ_hess_eq_zero_of_le hε.le hgt]
        apply ContinuousLinearMap.ext; intro v; simp
      have hfz : Ff' x w = 0 := by
        dsimp only [Ff']; rw [hzero]; apply ContinuousLinearMap.ext; intro v; simp
      rw [hfz, norm_zero]
  have hFf_int : ∀ x : E, Integrable (Ff x) volume := fun x => by
    have hcont : Continuous (Ff x) :=
      (hsupp_cont.smul ((η_grad_continuous ε).comp (continuous_id.sub continuous_const))).neg
    refine hcont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x ε) fun w hw => ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    by_contra hlt
    have h0 : η_grad ε (w - x) = 0 := by
      unfold η_grad; rw [ρ_grad_eq_zero_of_le hε.le (le_of_not_ge hlt), smul_zero]
    exact hw (by simp [Ff, h0])
  have hFf'_cont : Continuous (Ff' x₀) :=
    hsupp_cont.smul ((η_hess_continuous ε).comp (continuous_id.sub continuous_const))
  have hres := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x₀ zero_lt_one)
    (Filter.Eventually.of_forall fun x => (hFf_int x).aestronglyMeasurable)
    (hFf_int x₀)
    hFf'_cont.aestronglyMeasurable
    (Filter.Eventually.of_forall hle)
    hbound_int
    (Filter.Eventually.of_forall fun w x _ => hderiv x w)
  have hGfun : (fun x : E => ∫ w : E, Ff x w) = G_grad K ε := by
    funext x; simp [Ff, G_grad, integral_neg]
  rw [hGfun] at hres
  exact hres

private lemma G_integrand_int {K : Set E} (hne : K.Nonempty) (hcpt : IsCompact K)
    (hsub : K ⊆ Metric.closedBall (0 : E) R₀) {ε : ℝ} (hε : 0 < ε) (x : E) :
    Integrable (fun y : E => supp K (x + y) * η ε y) volume := by
  have hcont : Continuous (fun y : E => supp K (x + y) * η ε y) :=
    ((supp_continuous hne hcpt hsub).comp (continuous_const.add continuous_id)).mul
      (continuous_const.mul (ρ_continuous ε))
  refine hcont.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) ε) fun y hy => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  exact hy (by simp [η_eq_zero_of_le hε (le_of_not_ge hlt)])

private lemma G_convex {K : Set E} (hne : K.Nonempty) (hcpt : IsCompact K)
    (hsub : K ⊆ Metric.closedBall (0 : E) R₀) {ε : ℝ} (hε : 0 < ε) :
    ConvexOn ℝ Set.univ (G K ε) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  unfold G
  simp only [smul_eq_mul]
  rw [← integral_const_mul a, ← integral_const_mul b,
    ← integral_add ((G_integrand_int hne hcpt hsub hε x).const_mul a)
      ((G_integrand_int hne hcpt hsub hε y).const_mul b)]
  refine integral_mono (G_integrand_int hne hcpt hsub hε (a • x + b • y))
    (((G_integrand_int hne hcpt hsub hε x).const_mul a).add
      ((G_integrand_int hne hcpt hsub hε y).const_mul b)) fun z => ?_
  dsimp only
  have harg : (a • x + b • y) + z = a • (x + z) + b • (y + z) := by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
  have hle : supp K ((a • x + b • y) + z) ≤ a * supp K (x + z) + b * supp K (y + z) := by
    rw [harg]
    calc supp K (a • (x + z) + b • (y + z))
        ≤ supp K (a • (x + z)) + supp K (b • (y + z)) := supp_add_le hne hcpt _ _
      _ = a * supp K (x + z) + b * supp K (y + z) := by
          rw [supp_smul hne hcpt ha, supp_smul hne hcpt hb]
  have hη := η_nonneg hε z
  nlinarith

private lemma G_hess_psd {K : Set E} (hne : K.Nonempty) (hcpt : IsCompact K)
    (hsub : K ⊆ Metric.closedBall (0 : E) R₀) {ε : ℝ} (hε : 0 < ε) (x v : E) :
    0 ≤ inner ℝ (G_hess K ε x v) v := by
  let φ : ℝ → ℝ := fun t => G K ε (x + t • v)
  let φ' : ℝ → ℝ := fun t => inner ℝ (G_grad K ε (x + t • v)) v
  have hφ_d : ∀ t : ℝ, HasDerivAt φ (φ' t) t := by
    intro t
    have hline : HasDerivAt (fun s : ℝ => x + s • v) v t := by
      have h1 : HasDerivAt (fun s : ℝ => s • v) v t := by
        simpa using (hasDerivAt_id t).smul_const v
      exact h1.const_add x
    have hcomp := (G_hasFDerivAt hne hcpt hsub hε (x + t • v)).comp_hasDerivAt t hline
    exact hcomp.congr_deriv (by simp [φ', innerSL_apply_apply])
  have hφ'_d : HasDerivAt φ' (inner ℝ (G_hess K ε x v) v) 0 := by
    have hline : HasDerivAt (fun s : ℝ => x + s • v) v (0 : ℝ) := by
      have h1 : HasDerivAt (fun s : ℝ => s • v) v (0 : ℝ) := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
      exact h1.const_add x
    have hcomp := (G_grad_hasFDerivAt hne hcpt hsub hε (x + (0 : ℝ) • v)).comp_hasDerivAt (0 : ℝ) hline
    rw [zero_smul, add_zero] at hcomp
    have h1 := ((innerSL ℝ v).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp)
    have h2 : HasDerivAt φ' (inner ℝ v (G_hess K ε x v)) 0 := by
      refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      simp [φ', real_inner_comm]
    rwa [real_inner_comm] at h2
  have hφ_conv : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun s _ t _ a b ha hb hab => ?_⟩
    have harg : x + (a * s + b * t) • v = a • (x + s • v) + b • (x + t • v) := by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul, smul_smul, smul_smul,
        ← add_smul]
    change G K ε (x + (a * s + b * t) • v) ≤ a * G K ε (x + s • v) + b * G K ε (x + t • v)
    rw [harg]
    exact (G_convex hne hcpt hsub hε).2 trivial trivial ha hb hab
  have hmono : ∀ t : ℝ, 0 < t → φ' 0 ≤ φ' t := by
    intro t ht
    have h1 : φ' 0 ≤ (φ t - φ 0) / t := by
      have hsec := hφ_conv.le_slope_of_hasDerivAt (x := 0) (y := t) trivial trivial ht (hφ_d 0)
      simpa [slope_def_field] using hsec
    have h2 : (φ t - φ 0) / t ≤ φ' t := by
      have hsec := hφ_conv.slope_le_of_hasDerivAt (x := 0) (y := t) trivial trivial ht (hφ_d t)
      simpa [slope_def_field] using hsec
    linarith
  have htend := (hasDerivAt_iff_tendsto_slope_zero.mp hφ'_d)
  have hnn : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 ≤ t⁻¹ • (φ' (0 + t) - φ' 0) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [zero_add, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr (hmono t ht))
  have htend_nat : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) • (φ' (0 + ((n : ℝ) + 1)⁻¹) - φ' 0))
      Filter.atTop (nhds (inner ℝ (G_hess K ε x v) v)) := by
    have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_one_div_add_atTop_nhds_zero_nat (Filter.Eventually.of_forall fun n => ?_)
      simp [Set.mem_compl_iff, Nat.cast_add_one_ne_zero]
    exact (htend.comp h1).congr fun n => by simp [one_div]
  refine ge_of_tendsto htend_nat (Filter.Eventually.of_forall fun n => ?_)
  have ht : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
  rw [zero_add, smul_eq_mul]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (hmono _ ht))

private noncomputable def Cε (ε : ℝ) : ℝ :=
  ∫ y : E, ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + y‖ * η ε y

private lemma Cε_bounds {ε : ℝ} (hε : 0 < ε) : 1 ≤ Cε ε ∧ Cε ε ≤ 1 + ε := by
  let e0 : E := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have hint_fn : ∀ v : E, Integrable (fun y : E => ‖v + y‖ * η ε y) volume := fun v => by
    have hcont : Continuous (fun y : E => ‖v + y‖ * η ε y) :=
      ((continuous_const.add continuous_id).norm).mul (continuous_const.mul (ρ_continuous ε))
    refine hcont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) ε) fun y hy => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt
    exact hy (by simp [η_eq_zero_of_le hε (le_of_not_ge hlt)])
  have hη_int : Integrable (η ε) volume := (ρ_integrable hε).const_mul _
  constructor
  · have hneg : Cε ε = ∫ y : E, ‖e0 + (-y)‖ * η ε y := by
      unfold Cε
      have h := integral_neg_eq_self (fun y : E => ‖e0 + y‖ * η ε y) volume
      refine h.symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_))
      simp [η, ρ, norm_neg]
    have h2 : 2 * Cε ε = ∫ y : E, (‖e0 + y‖ + ‖e0 + (-y)‖) * η ε y := by
      calc 2 * Cε ε = Cε ε + Cε ε := by ring
        _ = (∫ y : E, ‖e0 + y‖ * η ε y) + ∫ y : E, ‖e0 + (-y)‖ * η ε y := by rw [← hneg]; rfl
        _ = ∫ y : E, (‖e0 + y‖ * η ε y + ‖e0 + (-y)‖ * η ε y) := by
            rw [← integral_add (hint_fn e0)]
            have hcont2 : Integrable (fun y : E => ‖e0 + (-y)‖ * η ε y) volume := by
              have hcomp := (hint_fn e0).comp_neg
              refine hcomp.congr (Filter.Eventually.of_forall fun y => ?_)
              simp [η, ρ, norm_neg]
            exact hcont2
        _ = ∫ y : E, (‖e0 + y‖ + ‖e0 + (-y)‖) * η ε y := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
    have hge : 2 ≤ 2 * Cε ε := by
      rw [h2]
      have h1 : (2 : ℝ) = ∫ y : E, 2 * η ε y := by rw [integral_const_mul, η_integral_one hε, mul_one]
      rw [h1]
      refine integral_mono (hη_int.const_mul 2) ?_ fun y => ?_
      · have hcomp : Integrable (fun y : E => ‖e0 + (-y)‖ * η ε y) volume := by
          refine (hint_fn e0).comp_neg.congr (Filter.Eventually.of_forall fun y => ?_)
          simp [η, ρ, norm_neg]
        refine ((hint_fn e0).add hcomp).congr (Filter.Eventually.of_forall fun y => by
          simp only [Pi.add_apply]; ring)
      · have htri : 2 ≤ ‖e0 + y‖ + ‖e0 + (-y)‖ := by
          have hsum : (e0 + y) + (e0 + (-y)) = (2 : ℝ) • e0 := by rw [two_smul]; abel
          have hle := norm_add_le (e0 + y) (e0 + (-y))
          rw [hsum, norm_smul, Real.norm_of_nonneg (by norm_num), he0, mul_one] at hle
          exact hle
        exact mul_le_mul_of_nonneg_right htri (η_nonneg hε y)
    linarith
  · unfold Cε
    have h1 : 1 + ε = ∫ y : E, (1 + ε) * η ε y := by
      rw [integral_const_mul, η_integral_one hε, mul_one]
    rw [h1]
    refine integral_mono (hint_fn e0) (hη_int.const_mul (1 + ε)) fun y => ?_
    by_cases hy : ‖y‖ ≤ ε
    · have htri : ‖e0 + y‖ ≤ 1 + ε := by
        have h := norm_add_le e0 y
        rw [he0] at h; linarith
      exact mul_le_mul_of_nonneg_right htri (η_nonneg hε y)
    · rw [η_eq_zero_of_le hε (le_of_not_ge hy), mul_zero, mul_zero]

private lemma G_width_const {K : Set E} (hK : IsConstantWidthOne K)
    (hsub : K ⊆ Metric.closedBall (0 : E) R₀) {ε : ℝ} (hε : 0 < ε)
    {u : E} (hu : ‖u‖ = 1) : G K ε u + G K ε (-u) = Cε ε := by
  have hint_neg : Integrable (fun y : E => supp K (-(u + y)) * η ε y) volume := by
    refine (G_integrand_int hK.1 hK.2.1 hsub hε (-u)).comp_neg.congr
      (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    have h1 : -u + -y = -(u + y) := by abel
    rw [h1]
    simp [η, ρ, norm_neg]
  have hneg : G K ε (-u) = ∫ y : E, supp K (-(u + y)) * η ε y := by
    unfold G
    have h := integral_neg_eq_self (fun y : E => supp K (-u + y) * η ε y) volume
    refine h.symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_))
    dsimp only
    have h1 : -u + -y = -(u + y) := by abel
    rw [h1]
    simp [η, ρ, norm_neg]
  rw [hneg]
  unfold G
  rw [← integral_add (G_integrand_int hK.1 hK.2.1 hsub hε u) hint_neg]
  have hsum : (∫ y : E, (supp K (u + y) * η ε y + supp K (-(u + y)) * η ε y)) =
      ∫ y : E, ‖u + y‖ * η ε y := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [← add_mul, supp_width hK (u + y)]
  rw [hsum]
  obtain ⟨g, hg⟩ := exists_linearIsometry_map_unit u hu
  unfold Cε
  have hchg := g.measurePreserving.integral_comp g.toHomeomorph.measurableEmbedding
    (fun y : E => ‖u + y‖ * η ε y)
  rw [← hchg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  have hn : ‖u + g y‖ = ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + y‖ := by
    rw [← hg, ← map_add, g.norm_map]
  have hηg : η ε (g y) = η ε y := by simp [η, ρ, g.norm_map]
  rw [hn, hηg]

private lemma G_radial_defect {K : Set E} (hK : IsConstantWidthOne K)
    (hsub : K ⊆ Metric.closedBall (0 : E) R₀) {ε : ℝ} (hε : 0 < ε)
    {u : E} (_hu : ‖u‖ = 1) : -ε ≤ G K ε u - inner ℝ (G_grad K ε u) u := by
  let φ : ℝ → ℝ := fun s => G K ε (s • u)
  have hφ_d : HasDerivAt φ (inner ℝ (G_grad K ε u) u) (1 : ℝ) := by
    have hline : HasDerivAt (fun s : ℝ => s • u) u (1 : ℝ) := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const u
    have hcomp := (G_hasFDerivAt hK.1 hK.2.1 hsub hε ((1 : ℝ) • u)).comp_hasDerivAt (1 : ℝ) hline
    rw [one_smul] at hcomp
    exact hcomp.congr_deriv (by simp [innerSL_apply_apply])
  have hφ_conv : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun s _ t _ a b ha hb hab => ?_⟩
    change G K ε ((a * s + b * t) • u) ≤ a * G K ε (s • u) + b * G K ε (t • u)
    rw [add_smul, mul_smul, mul_smul]
    exact (G_convex hK.1 hK.2.1 hsub hε).2 trivial trivial ha hb hab
  have hderiv_le : inner ℝ (G_grad K ε u) u ≤ G K ε ((2 : ℝ) • u) - G K ε u := by
    have hsec := hφ_conv.le_slope_of_hasDerivAt (x := 1) (y := 2) trivial trivial (by norm_num) hφ_d
    simp only [φ, slope_def_field, one_smul] at hsec
    linarith
  have hdiff_le : G K ε ((2 : ℝ) • u) - G K ε u ≤ supp K u := by
    unfold G
    rw [← integral_sub (G_integrand_int hK.1 hK.2.1 hsub hε ((2 : ℝ) • u))
      (G_integrand_int hK.1 hK.2.1 hsub hε u)]
    have h1 : supp K u = ∫ y : E, supp K u * η ε y := by
      rw [integral_const_mul, η_integral_one hε, mul_one]
    rw [h1]
    have hη_int : Integrable (η ε) volume := (ρ_integrable hε).const_mul _
    refine integral_mono
      ((G_integrand_int hK.1 hK.2.1 hsub hε ((2 : ℝ) • u)).sub
        (G_integrand_int hK.1 hK.2.1 hsub hε u))
      (hη_int.const_mul (supp K u)) fun y => ?_
    rw [← sub_mul]
    have hsub_le : supp K ((2 : ℝ) • u + y) - supp K (u + y) ≤ supp K u := by
      have harg : (2 : ℝ) • u + y = (u + y) + u := by rw [two_smul]; abel
      rw [harg]
      linarith [supp_add_le hK.1 hK.2.1 (u + y) u]
    exact mul_le_mul_of_nonneg_right hsub_le (η_nonneg hε y)
  have hG_ge : supp K u - ε ≤ G K ε u := by
    unfold G
    have h1 : supp K u - ε = ∫ y : E, (supp K u - ε) * η ε y := by
      rw [integral_const_mul, η_integral_one hε, mul_one]
    rw [h1]
    have hη_int : Integrable (η ε) volume := (ρ_integrable hε).const_mul _
    refine integral_mono (hη_int.const_mul (supp K u - ε))
      (G_integrand_int hK.1 hK.2.1 hsub hε u) fun y => ?_
    by_cases hy : ‖y‖ ≤ ε
    · have hlip := (abs_le.mp (supp_lip hK.1 hK.2.1 hsub (u + y) u)).1
      rw [add_sub_cancel_left] at hlip
      have hR0 : R₀ ≤ 1 := by norm_num [R₀]
      have hle : supp K u - ε ≤ supp K (u + y) := by nlinarith [norm_nonneg y]
      exact mul_le_mul_of_nonneg_right hle (η_nonneg hε y)
    · rw [η_eq_zero_of_le hε (le_of_not_ge hy), mul_zero, mul_zero]
  linarith

private lemma G_close {K : Set E} (hne : K.Nonempty) (hcpt : IsCompact K)
    (hsub : K ⊆ Metric.closedBall (0 : E) R₀) {ε : ℝ} (hε : 0 < ε) (x : E) :
    |G K ε x - supp K x| ≤ ε := by
  have h1 : supp K x = ∫ y : E, supp K x * η ε y := by
    rw [integral_const_mul, η_integral_one hε, mul_one]
  have hη_int : Integrable (η ε) volume := (ρ_integrable hε).const_mul _
  have hdiff : G K ε x - supp K x = ∫ y : E, (supp K (x + y) - supp K x) * η ε y := by
    unfold G
    conv_lhs => rw [h1]
    rw [← integral_sub (G_integrand_int hne hcpt hsub hε x) (hη_int.const_mul (supp K x))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => by dsimp only; ring)
  rw [hdiff]
  have habs := norm_integral_le_integral_norm (μ := volume)
    (fun y : E => (supp K (x + y) - supp K x) * η ε y)
  rw [Real.norm_eq_abs] at habs
  have hle : ∫ y : E, ‖(supp K (x + y) - supp K x) * η ε y‖ ≤ ∫ y : E, ε * η ε y := by
    refine integral_mono (((G_integrand_int hne hcpt hsub hε x).sub
      (hη_int.const_mul (supp K x))).congr (Filter.Eventually.of_forall fun y => by
        simp only [Pi.sub_apply]; ring)).norm
      (hη_int.const_mul ε) fun y => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (η_nonneg hε y)]
    by_cases hy : ‖y‖ ≤ ε
    · have hlip := supp_lip hne hcpt hsub (x + y) x
      rw [add_sub_cancel_left] at hlip
      have hR0 : R₀ ≤ 1 := by norm_num [R₀]
      have hbd : |supp K (x + y) - supp K x| ≤ ε := by nlinarith [norm_nonneg y]
      exact mul_le_mul_of_nonneg_right hbd (η_nonneg hε y)
    · rw [η_eq_zero_of_le hε (le_of_not_ge hy), mul_zero, mul_zero]
  rw [integral_const_mul, η_integral_one hε, mul_one] at hle
  linarith



private structure SmoothSupp where
  val : E → ℝ
  grad : E → E
  hess : E → E →L[ℝ] E
  pos_hom : ∀ t : ℝ, 0 ≤ t → ∀ x : E, val (t • x) = t * val x
  pos_on_sphere : ∀ u : E, ‖u‖ = 1 → 0 < val u
  hasDeriv : ∀ x : E, x ≠ 0 → HasFDerivAt val (innerSL ℝ (grad x)) x
  grad_hasDeriv : ∀ x : E, x ≠ 0 → HasFDerivAt grad (hess x) x
  hess_orth : ∀ u : E, ‖u‖ = 1 → ∀ v : E, inner ℝ u (hess u v) = 0
  hess_symm : ∀ u : E, ‖u‖ = 1 → ∀ v w : E, inner ℝ u v = 0 → inner ℝ u w = 0 →
    inner ℝ (hess u v) w = inner ℝ v (hess u w)
  hess_pos : ∀ u : E, ‖u‖ = 1 → ∀ v : E, v ≠ 0 → inner ℝ u v = 0 → 0 < inner ℝ (hess u v) v
  hess_cont : ContinuousOn (fun p : E × E => hess p.1 p.2) ({x : E | x ≠ 0} ×ˢ Set.univ)

private lemma G_hess_eq_conv (K : Set E) (ε : ℝ) (x : E) :
    G_hess K ε x = ∫ y : E, supp K (x + y) • η_hess ε y := by
  unfold G_hess
  rw [← integral_add_right_eq_self (μ := volume) (fun w : E => supp K w • η_hess ε (w - x)) x]
  congr 1; funext y; rw [add_sub_cancel_right, add_comm]

private lemma G_hess_continuous {K : Set E} (hne : K.Nonempty) (hcpt : IsCompact K)
    (hsub : K ⊆ Metric.closedBall (0 : E) R₀) {ε : ℝ} (hε : 0 < ε) :
    Continuous (G_hess K ε) := by
  have hsupp_cont : Continuous (supp K) := supp_continuous hne hcpt hsub
  have hη_zero : ∀ y : E, ε ≤ ‖y‖ → η_hess ε y = 0 := fun y hy => by
    unfold η_hess; rw [ρ_hess_eq_zero_of_le hε.le hy]; apply ContinuousLinearMap.ext; intro z; simp
  have hint_norm : Integrable (fun y : E => ‖η_hess ε y‖) volume := by
    refine (η_hess_continuous ε).norm.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) ε) fun y hy => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt
    exact hy (by dsimp only; rw [hη_zero y (le_of_not_ge hlt), norm_zero])
  have hint_x : ∀ x : E, Integrable (fun y : E => supp K (x + y) • η_hess ε y) volume := fun x => by
    refine ((hsupp_cont.comp (continuous_const.add continuous_id)).smul
      (η_hess_continuous ε)).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) ε) fun y hy => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt
    exact hy (by apply ContinuousLinearMap.ext; intro z; simp [hη_zero y (le_of_not_ge hlt)])
  let L : ℝ := R₀ * ∫ y : E, ‖η_hess ε y‖
  have hL_nn : 0 ≤ L := mul_nonneg (by norm_num [R₀]) (integral_nonneg fun y => norm_nonneg _)
  have hlip : ∀ x₁ x₂ : E, ‖G_hess K ε x₁ - G_hess K ε x₂‖ ≤ L * ‖x₁ - x₂‖ := by
    intro x₁ x₂
    have hdiff : G_hess K ε x₁ - G_hess K ε x₂ =
        ∫ y : E, (supp K (x₁ + y) - supp K (x₂ + y)) • η_hess ε y := by
      rw [G_hess_eq_conv, G_hess_eq_conv, ← integral_sub (hint_x x₁) (hint_x x₂)]
      congr 1; funext y; exact (sub_smul (supp K (x₁ + y)) (supp K (x₂ + y)) (η_hess ε y)).symm
    rw [hdiff]
    have h1 := norm_integral_le_integral_norm (μ := volume)
      (fun y : E => (supp K (x₁ + y) - supp K (x₂ + y)) • η_hess ε y)
    have h2 : ∫ y : E, ‖(supp K (x₁ + y) - supp K (x₂ + y)) • η_hess ε y‖ ≤
        ∫ y : E, (R₀ * ‖x₁ - x₂‖) * ‖η_hess ε y‖ := by
      refine integral_mono (((hint_x x₁).sub (hint_x x₂)).congr
        (Filter.Eventually.of_forall fun y => by
          simp only [Pi.sub_apply]
          exact (sub_smul (supp K (x₁ + y)) (supp K (x₂ + y)) (η_hess ε y)).symm)).norm
        (hint_norm.const_mul (R₀ * ‖x₁ - x₂‖)) fun y => ?_
      rw [norm_smul, Real.norm_eq_abs]
      have hl := supp_lip hne hcpt hsub (x₁ + y) (x₂ + y)
      rw [add_sub_add_right_eq_sub] at hl
      exact mul_le_mul_of_nonneg_right hl (norm_nonneg _)
    rw [integral_const_mul] at h2
    calc ‖∫ y : E, (supp K (x₁ + y) - supp K (x₂ + y)) • η_hess ε y‖
        ≤ (R₀ * ‖x₁ - x₂‖) * ∫ y : E, ‖η_hess ε y‖ := h1.trans h2
      _ = L * ‖x₁ - x₂‖ := by dsimp [L]; ring
  rw [Metric.continuous_iff]
  intro x δ hδ
  refine ⟨δ / (L + 1), div_pos hδ (by linarith), fun y hy => ?_⟩
  rw [dist_eq_norm] at hy ⊢
  have hle := hlip y x
  have hL1 : 0 < L + 1 := by linarith
  have hlt : L * ‖y - x‖ < δ := by
    calc L * ‖y - x‖ ≤ L * (δ / (L + 1)) := mul_le_mul_of_nonneg_left hy.le hL_nn
      _ < (L + 1) * (δ / (L + 1)) := mul_lt_mul_of_pos_right (by linarith) (div_pos hδ hL1)
      _ = δ := mul_div_cancel₀ δ hL1.ne'
  linarith

private lemma G_hess_symm {K : Set E} (hne : K.Nonempty) (hcpt : IsCompact K)
    (hsub : K ⊆ Metric.closedBall (0 : E) R₀) {ε : ℝ} (hε : 0 < ε) (x v w : E) :
    inner ℝ (G_hess K ε x v) w = inner ℝ v (G_hess K ε x w) := by
  have hsupp_cont : Continuous (supp K) := supp_continuous hne hcpt hsub
  have hint : Integrable (fun y : E => supp K y • η_hess ε (y - x)) volume := by
    have hcont : Continuous (fun y : E => supp K y • η_hess ε (y - x)) :=
      hsupp_cont.smul ((η_hess_continuous ε).comp (continuous_id.sub continuous_const))
    refine hcont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x ε) fun y hy => ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    by_contra hlt
    have h0 : η_hess ε (y - x) = 0 := by
      unfold η_hess; rw [ρ_hess_eq_zero_of_le hε.le (le_of_not_ge hlt)]
      apply ContinuousLinearMap.ext; intro z; simp
    exact hy (by dsimp only; rw [h0]; apply ContinuousLinearMap.ext; intro z; simp)
  let ev1 : (E →L[ℝ] E) →L[ℝ] ℝ := (innerSL ℝ w).comp (ContinuousLinearMap.apply ℝ E v)
  let ev2 : (E →L[ℝ] E) →L[ℝ] ℝ := (innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ E w)
  have h1 : inner ℝ (G_hess K ε x v) w = ev1 (G_hess K ε x) := by
    simp [ev1, real_inner_comm]
  have h2 : inner ℝ v (G_hess K ε x w) = ev2 (G_hess K ε x) := by
    simp [ev2]
  rw [h1, h2]
  unfold G_hess
  rw [← ev1.integral_comp_comm hint, ← ev2.integral_comp_comm hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [ev1, ev2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    innerSL_apply_apply, smul_apply, η_hess, ρ_hess, add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, inner_smul_right, inner_add_right]
  rw [real_inner_comm v w, real_inner_comm (y - x) v, real_inner_comm (y - x) w]
  ring

private lemma hasFDerivAt_norm_E {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E => ‖y‖) (innerSL ℝ (‖x‖⁻¹ • x)) x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hpos
  have hcomp := (Real.hasDerivAt_sqrt hsq_pos.ne').hasFDerivAt.comp x (hasFDerivAt_norm_sq_E x)
  have hfun : (Real.sqrt ∘ fun y : E => ‖y‖ ^ 2) = fun y : E => ‖y‖ := by
    funext y; exact Real.sqrt_sq (norm_nonneg y)
  rw [hfun] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply,
    real_inner_smul_left, Real.sqrt_sq hpos.le]
  field_simp [hpos.ne']

private noncomputable def unitMap (x : E) : E := ‖x‖⁻¹ • x

private noncomputable def unitMap' (x : E) : E →L[ℝ] E :=
  ‖x‖⁻¹ • (ContinuousLinearMap.id ℝ E - (innerSL ℝ (unitMap x)).smulRight (unitMap x))

private lemma unitMap_hasFDerivAt {x : E} (hx : x ≠ 0) :
    HasFDerivAt unitMap (unitMap' x) x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hinv := (hasDerivAt_inv hpos.ne').hasFDerivAt.comp x (hasFDerivAt_norm_E hx)
  have hmul := hinv.smul (hasFDerivAt_id (𝕜 := ℝ) x)
  refine hmul.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  ext i
  simp only [unitMap', unitMap, add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul, id_eq,
    Function.comp_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]
  field_simp [hpos.ne']
  ring

private noncomputable def Hval (K : Set E) (ε : ℝ) (x : E) : ℝ :=
  if x = 0 then 0 else (Cε ε + 4 * ε)⁻¹ * ‖x‖ * (G K ε (unitMap x) + 2 * ε)

private noncomputable def g0 (K : Set E) (ε : ℝ) (w : E) : E :=
  (Cε ε + 4 * ε)⁻¹ • ((G K ε w + 2 * ε - inner ℝ (G_grad K ε w) w) • w + G_grad K ε w)

private noncomputable def g0' (K : Set E) (ε : ℝ) (w : E) : E →L[ℝ] E :=
  (Cε ε + 4 * ε)⁻¹ • (
    (-((innerSL ℝ w).comp (G_hess K ε w))).smulRight w +
    (G K ε w + 2 * ε - inner ℝ (G_grad K ε w) w) • ContinuousLinearMap.id ℝ E +
    G_hess K ε w)

private lemma g0_hasFDerivAt {K : Set E} (hne : K.Nonempty) (hcpt : IsCompact K)
    (hsub : K ⊆ Metric.closedBall (0 : E) R₀) {ε : ℝ} (hε : 0 < ε) (w : E) :
    HasFDerivAt (g0 K ε) (g0' K ε w) w := by
  have hG := G_hasFDerivAt hne hcpt hsub hε w
  have hGg := G_grad_hasFDerivAt hne hcpt hsub hε w
  have hdot := hGg.inner ℝ (hasFDerivAt_id (𝕜 := ℝ) w)
  have hsc : HasFDerivAt (fun z : E => G K ε z + 2 * ε - inner ℝ (G_grad K ε z) z)
      (-((innerSL ℝ w).comp (G_hess K ε w))) w := by
    have h1 := (hG.add_const (2 * ε)).sub hdot
    refine h1.congr_fderiv ?_
    ext v
    simp only [sub_apply, neg_apply, ContinuousLinearMap.comp_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, id_eq]
    rw [real_inner_comm (G_hess K ε w v) w]
    ring
  have hmul := (hsc.smul (hasFDerivAt_id (𝕜 := ℝ) w)).add hGg
  have htot := hmul.const_smul (Cε ε + 4 * ε)⁻¹
  have htot' : HasFDerivAt (g0 K ε) _ w :=
    htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  refine htot'.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  ext i
  simp only [g0', add_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    smul_eq_mul, id_eq, PiLp.add_apply, PiLp.smul_apply]
  ring

private noncomputable def Hgrad (K : Set E) (ε : ℝ) (x : E) : E := g0 K ε (unitMap x)
private noncomputable def Hhess (K : Set E) (ε : ℝ) (x : E) : E →L[ℝ] E :=
  (g0' K ε (unitMap x)).comp (unitMap' x)

private lemma Hval_hasFDerivAt {K : Set E} (hne : K.Nonempty) (hcpt : IsCompact K)
    (hsub : K ⊆ Metric.closedBall (0 : E) R₀) {ε : ℝ} (hε : 0 < ε) {x : E} (hx : x ≠ 0) :
    HasFDerivAt (Hval K ε) (innerSL ℝ (Hgrad K ε x)) x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnorm := hasFDerivAt_norm_E hx
  have hu := unitMap_hasFDerivAt hx
  have hGu := ((G_hasFDerivAt hne hcpt hsub hε (unitMap x)).comp x hu).add_const (2 * ε)
  have hmul := (hnorm.const_mul (Cε ε + 4 * ε)⁻¹).mul hGu
  have hev : Hval K ε =ᶠ[nhds x] fun y : E =>
      (Cε ε + 4 * ε)⁻¹ * ‖y‖ * (G K ε (unitMap y) + 2 * ε) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    simp [Hval, hy]
  have hmul' := hmul.congr_of_eventuallyEq hev
  refine hmul'.congr_fderiv ?_
  ext v
  simp only [Hgrad, g0, unitMap', unitMap, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul, Function.comp_apply,
    real_inner_smul_left, inner_add_left, real_inner_smul_right, inner_sub_right]
  field_simp [hpos.ne']
  ring

private lemma Hgrad_hasFDerivAt {K : Set E} (hne : K.Nonempty) (hcpt : IsCompact K)
    (hsub : K ⊆ Metric.closedBall (0 : E) R₀) {ε : ℝ} (hε : 0 < ε) {x : E} (hx : x ≠ 0) :
    HasFDerivAt (Hgrad K ε) (Hhess K ε x) x :=
  (g0_hasFDerivAt hne hcpt hsub hε (unitMap x)).comp x (unitMap_hasFDerivAt hx)

private noncomputable def mkSmoothSupp {K : Set E} (hK : IsConstantWidthOne K)
    (hsub : K ⊆ Metric.closedBall (0 : E) R₀) {ε : ℝ} (hε : 0 < ε) (hε_small : ε ≤ 1 / 100) :
    SmoothSupp where
  val := Hval K ε
  grad := Hgrad K ε
  hess := Hhess K ε
  pos_hom := by
    intro t ht x
    by_cases ht0 : t = 0
    · subst ht0; simp [Hval]
    · by_cases hx : x = 0
      · subst hx; simp [Hval]
      · have htx : t • x ≠ 0 := smul_ne_zero ht0 hx
        have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
        have hu : unitMap (t • x) = unitMap x := by
          unfold unitMap
          rw [norm_smul, Real.norm_of_nonneg ht, mul_inv, smul_smul]
          congr 1; field_simp [ht_pos.ne']
        simp only [Hval, htx, hx, ↓reduceIte, norm_smul, Real.norm_of_nonneg ht, hu]
        ring
  pos_on_sphere := by
    intro u hu
    have hu_ne : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
    have hunit : unitMap u = u := by unfold unitMap; rw [hu, inv_one, one_smul]
    have hC := (Cε_bounds hε).1
    have hsupp_ge : 1 - R₀ ≤ supp K u := by
      have hw := supp_width hK u
      rw [hu] at hw
      have hneg := (abs_le.mp (supp_abs_le hK.1 hK.2.1 hsub (-u))).2
      rw [norm_neg, hu, mul_one] at hneg
      linarith
    have hG_ge := (abs_le.mp (G_close hK.1 hK.2.1 hsub hε u)).1
    have hpos_num : 0 < G K ε u + 2 * ε := by
      have hR0 : R₀ = 597 / 1000 := rfl
      linarith
    simp only [Hval, hu_ne, ↓reduceIte, hu, mul_one, hunit]
    exact mul_pos (inv_pos.mpr (by linarith)) hpos_num
  hasDeriv := fun x hx => Hval_hasFDerivAt hK.1 hK.2.1 hsub hε hx
  grad_hasDeriv := fun x hx => Hgrad_hasFDerivAt hK.1 hK.2.1 hsub hε hx
  hess_orth := by
    intro u hu v
    have hunit : unitMap u = u := by unfold unitMap; rw [hu, inv_one, one_smul]
    simp only [Hhess, g0', unitMap', ContinuousLinearMap.comp_apply, add_apply, sub_apply,
      smul_apply, neg_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, hunit, hu, inv_one, one_smul, real_inner_smul_right, inner_add_right,
      real_inner_self_eq_norm_sq, inner_sub_right]
    ring
  hess_symm := by
    intro u hu v w huv huw
    have hunit : unitMap u = u := by unfold unitMap; rw [hu, inv_one, one_smul]
    simp only [Hhess, g0', unitMap', ContinuousLinearMap.comp_apply, add_apply, sub_apply,
      smul_apply, neg_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, hunit, hu, inv_one, one_smul, huv, huw, zero_smul, sub_zero,
      real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right]
    rw [real_inner_comm u v, huv, G_hess_symm hK.1 hK.2.1 hsub hε u v w]
    ring
  hess_pos := by
    intro u hu v hv huv
    have hunit : unitMap u = u := by unfold unitMap; rw [hu, inv_one, one_smul]
    simp only [Hhess, g0', unitMap', ContinuousLinearMap.comp_apply, add_apply, sub_apply,
      smul_apply, neg_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, hunit, hu, inv_one, one_smul, huv, zero_smul, sub_zero,
      real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq]
    have hC := (Cε_bounds hε).1
    have hα : 0 < (Cε ε + 4 * ε)⁻¹ := inv_pos.mpr (by linarith)
    have hdef := G_radial_defect hK hsub hε hu
    have hpsd := G_hess_psd hK.1 hK.2.1 hsub hε u v
    have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    have hterm : 0 < (G K ε u + 2 * ε - inner ℝ (G_grad K ε u) u) * ‖v‖ ^ 2 :=
      mul_pos (by linarith) hv2
    exact mul_pos hα (by linarith)
  hess_cont := by
    have hG_c : Continuous (G K ε) :=
      continuous_iff_continuousAt.mpr fun x => (G_hasFDerivAt hK.1 hK.2.1 hsub hε x).continuousAt
    have hGg_c : Continuous (G_grad K ε) :=
      continuous_iff_continuousAt.mpr fun x => (G_grad_hasFDerivAt hK.1 hK.2.1 hsub hε x).continuousAt
    have hGh_c : Continuous (G_hess K ε) := G_hess_continuous hK.1 hK.2.1 hsub hε
    let D : Set (E × E) := {x : E | x ≠ 0} ×ˢ Set.univ
    have hnorm_inv : ContinuousOn (fun p : E × E => ‖p.1‖⁻¹) D :=
      (continuous_fst.norm.continuousOn).inv₀ fun p hp => norm_ne_zero_iff.mpr hp.1
    have hu_c : ContinuousOn (fun p : E × E => unitMap p.1) D :=
      hnorm_inv.smul continuous_fst.continuousOn
    have hv_c : ContinuousOn (fun p : E × E => unitMap' p.1 p.2) D := by
      have hsub_c : ContinuousOn (fun p : E × E => p.2 - inner ℝ (unitMap p.1) p.2 • unitMap p.1) D :=
        continuous_snd.continuousOn.sub ((hu_c.inner (𝕜 := ℝ) continuous_snd.continuousOn).smul hu_c)
      exact hnorm_inv.smul hsub_c
    have hGh_apply : ContinuousOn (fun p : E × E => G_hess K ε (unitMap p.1) (unitMap' p.1 p.2)) D :=
      (hGh_c.comp_continuousOn hu_c).clm_apply hv_c
    have hcoef : ContinuousOn
        (fun p : E × E => G K ε (unitMap p.1) + 2 * ε - inner ℝ (G_grad K ε (unitMap p.1)) (unitMap p.1)) D :=
      ((hG_c.comp_continuousOn hu_c).add continuousOn_const).sub
        ((hGg_c.comp_continuousOn hu_c).inner (𝕜 := ℝ) hu_c)
    have hterm1 : ContinuousOn
        (fun p : E × E => (-(inner ℝ (unitMap p.1) (G_hess K ε (unitMap p.1) (unitMap' p.1 p.2)))) • unitMap p.1) D :=
      ((hu_c.inner (𝕜 := ℝ) hGh_apply).neg).smul hu_c
    have htot : ContinuousOn (fun p : E × E =>
        (Cε ε + 4 * ε)⁻¹ •
          ((-(inner ℝ (unitMap p.1) (G_hess K ε (unitMap p.1) (unitMap' p.1 p.2)))) • unitMap p.1 +
          (G K ε (unitMap p.1) + 2 * ε - inner ℝ (G_grad K ε (unitMap p.1)) (unitMap p.1)) • unitMap' p.1 p.2 +
          G_hess K ε (unitMap p.1) (unitMap' p.1 p.2))) D :=
      (continuousOn_const (c := (Cε ε + 4 * ε)⁻¹)).smul ((hterm1.add (hcoef.smul hv_c)).add hGh_apply)
    refine htot.congr fun p _ => ?_
    simp only [Hhess, g0', ContinuousLinearMap.comp_apply, add_apply, smul_apply, neg_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply]

private lemma Hval_width {K : Set E} (hK : IsConstantWidthOne K)
    (hsub : K ⊆ Metric.closedBall (0 : E) R₀) {ε : ℝ} (hε : 0 < ε)
    {u : E} (hu : ‖u‖ = 1) : Hval K ε u + Hval K ε (-u) = 1 := by
  have hu_ne : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
  have hnu_ne : -u ≠ 0 := neg_ne_zero.mpr hu_ne
  have hunit : unitMap u = u := by unfold unitMap; rw [hu, inv_one, one_smul]
  have hunit_n : unitMap (-u) = -u := by unfold unitMap; rw [norm_neg, hu, inv_one, one_smul]
  have hC := (Cε_bounds hε).1
  have hden : Cε ε + 4 * ε ≠ 0 := by linarith
  simp only [Hval, hu_ne, hnu_ne, ↓reduceIte, norm_neg, hu, mul_one, hunit, hunit_n]
  have hw := G_width_const hK hsub hε hu
  field_simp [hden]
  linarith

private lemma Hval_close {K : Set E} (hK : IsConstantWidthOne K)
    (hsub : K ⊆ Metric.closedBall (0 : E) R₀) {ε : ℝ} (hε : 0 < ε)
    {u : E} (hu : ‖u‖ = 1) : |Hval K ε u - supp K u| ≤ 8 * ε := by
  have hu_ne : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
  have hunit : unitMap u = u := by unfold unitMap; rw [hu, inv_one, one_smul]
  have ⟨hC1, hC2⟩ := Cε_bounds hε
  have hden : 0 < Cε ε + 4 * ε := by linarith
  have hG := abs_le.mp (G_close hK.1 hK.2.1 hsub hε u)
  have hs := abs_le.mp (supp_abs_le hK.1 hK.2.1 hsub u)
  rw [hu, mul_one] at hs
  have hR0 : R₀ ≤ 1 := by norm_num [R₀]
  simp only [Hval, hu_ne, ↓reduceIte, hu, mul_one, hunit]
  rw [abs_le]
  constructor
  · have h1 : (supp K u - 8 * ε) * (Cε ε + 4 * ε) ≤ G K ε u + 2 * ε := by
      nlinarith only [hC1, hC2, hG.1, hs.1, hs.2, hR0, hε]
    have h1' : supp K u - 8 * ε ≤ (G K ε u + 2 * ε) / (Cε ε + 4 * ε) :=
      (le_div_iff₀ hden).mpr h1
    rw [← div_eq_inv_mul]; linarith
  · have h2 : G K ε u + 2 * ε ≤ (supp K u + 8 * ε) * (Cε ε + 4 * ε) := by
      nlinarith only [hC1, hC2, hG.2, hs.1, hs.2, hR0, hε]
    have h2' : (G K ε u + 2 * ε) / (Cε ε + 4 * ε) ≤ supp K u + 8 * ε :=
      (div_le_iff₀ hden).mpr h2
    rw [← div_eq_inv_mul]; linarith

-- Module 3: Spherical Gauss-map volume formula for any SmoothSupp

private lemma SmoothSupp.val_zero (S : SmoothSupp) : S.val 0 = 0 := by
  have h := S.pos_hom 0 le_rfl 0
  simpa using h

private lemma SmoothSupp.val_pos (S : SmoothSupp) {x : E} (hx : x ≠ 0) : 0 < S.val x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u : E := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    exact inv_mul_cancel₀ hpos.ne'
  have hxu : x = ‖x‖ • u := by
    simp only [u, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  rw [hxu, S.pos_hom ‖x‖ hpos.le u]
  exact mul_pos hpos (S.pos_on_sphere u hu)

private lemma SmoothSupp.val_continuousOn (S : SmoothSupp) :
    ContinuousOn S.val {x : E | x ≠ 0} := fun x hx =>
  (S.hasDeriv x hx).continuousAt.continuousWithinAt

private lemma SmoothSupp.inner_grad_self (S : SmoothSupp) {x : E} (hx : x ≠ 0) :
    inner ℝ (S.grad x) x = S.val x := by
  have hline : HasDerivAt (fun t : ℝ => t • x) x (1 : ℝ) := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have h1 : HasDerivAt (fun t : ℝ => S.val (t • x)) (inner ℝ (S.grad x) x) (1 : ℝ) := by
    have hcomp := (S.hasDeriv ((1 : ℝ) • x) (by simpa using hx)).comp_hasDerivAt (1 : ℝ) hline
    simpa [Function.comp_def, innerSL_apply_apply] using hcomp
  have h2 : HasDerivAt (fun t : ℝ => S.val (t • x)) (S.val x) (1 : ℝ) := by
    have hev : (fun t : ℝ => S.val (t • x)) =ᶠ[nhds (1 : ℝ)] fun t : ℝ => t * S.val x := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with t ht
      exact S.pos_hom t (le_of_lt (Set.mem_Ioi.mp ht)) x
    exact ((hasDerivAt_id (1 : ℝ)).mul_const (S.val x) |>.congr_deriv (by simp)).congr_of_eventuallyEq hev
  exact h1.unique h2

private lemma SmoothSupp.grad_smul (S : SmoothSupp) {t : ℝ} (ht : 0 < t) {x : E} (hx : x ≠ 0) :
    S.grad (t • x) = S.grad x := by
  have htx : t • x ≠ 0 := smul_ne_zero ht.ne' hx
  have hsmul : HasFDerivAt (fun y : E => t • y) (t • ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).const_smul t
  have h1 := (S.hasDeriv (t • x) htx).comp x hsmul
  have h2 : HasFDerivAt (fun y : E => S.val (t • y)) (t • innerSL ℝ (S.grad x)) x := by
    have heq : (fun y : E => S.val (t • y)) = fun y : E => t * S.val y := by
      funext y; exact S.pos_hom t ht.le y
    rw [heq]
    exact (S.hasDeriv x hx).const_mul t
  have heq_fd := h1.unique h2
  have hzero : ∀ v : E, inner ℝ (S.grad (t • x) - S.grad x) v = 0 := by
    intro v
    have hv := congrArg (fun L : E →L[ℝ] ℝ => L v) heq_fd
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, real_inner_smul_right, smul_eq_mul] at hv
    have hv' : inner ℝ (S.grad (t • x)) v = inner ℝ (S.grad x) v := mul_left_cancel₀ ht.ne' hv
    rw [inner_sub_left, hv', sub_self]
  have hnorm := hzero (S.grad (t • x) - S.grad x)
  rw [real_inner_self_eq_norm_sq] at hnorm
  have hdiff : S.grad (t • x) - S.grad x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  exact sub_eq_zero.mp hdiff

private lemma SmoothSupp.hess_smul_inv (S : SmoothSupp) {t : ℝ} (ht : 0 < t) {x : E} (hx : x ≠ 0) :
    S.hess (t • x) = t⁻¹ • S.hess x := by
  have htx : t • x ≠ 0 := smul_ne_zero ht.ne' hx
  have hsmul : HasFDerivAt (fun y : E => t • y) (t • ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).const_smul t
  have h1 := (S.grad_hasDeriv (t • x) htx).comp x hsmul
  have hev : (fun y : E => S.grad (t • y)) =ᶠ[nhds x] S.grad := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact S.grad_smul ht hy
  have h2 := (S.grad_hasDeriv x hx).congr_of_eventuallyEq hev
  have heq := h1.unique h2
  apply ContinuousLinearMap.ext
  intro v
  have hv := congrArg (fun L : E →L[ℝ] E => L v) heq
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul] at hv
  calc S.hess (t • x) v = t⁻¹ • (t • S.hess (t • x) v) := by
        rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    _ = t⁻¹ • S.hess x v := by rw [hv]

private lemma SmoothSupp.hess_self (S : SmoothSupp) {x : E} (hx : x ≠ 0) :
    S.hess x x = 0 := by
  have hline : HasDerivAt (fun t : ℝ => t • x) x (1 : ℝ) := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have h1 : HasDerivAt (fun t : ℝ => S.grad (t • x)) (S.hess x x) (1 : ℝ) := by
    have hcomp := (S.grad_hasDeriv ((1 : ℝ) • x) (by simpa using hx)).comp_hasDerivAt (1 : ℝ) hline
    simpa [Function.comp_def] using hcomp
  have h2 : HasDerivAt (fun t : ℝ => S.grad (t • x)) (0 : E) (1 : ℝ) := by
    have hev : (fun t : ℝ => S.grad (t • x)) =ᶠ[nhds (1 : ℝ)] fun _ => S.grad x := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with t ht
      exact S.grad_smul (Set.mem_Ioi.mp ht) hx
    exact (hasDerivAt_const (1 : ℝ) (S.grad x)).congr_of_eventuallyEq hev
  exact h1.unique h2

private lemma SmoothSupp.hess_pos_of_not_parallel (S : SmoothSupp) {x : E} (hx : x ≠ 0) {v : E}
    (hnp : ∀ c : ℝ, v ≠ c • x) : 0 < inner ℝ (S.hess x v) v := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u : E := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    exact inv_mul_cancel₀ hpos.ne'
  have hu_ne : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
  have hxu : x = ‖x‖ • u := by simp only [u, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  have hhess : S.hess x = ‖x‖⁻¹ • S.hess u := by
    conv_lhs => rw [hxu]
    exact S.hess_smul_inv hpos hu_ne
  let w : E := v - inner ℝ u v • u
  have huw : inner ℝ u w = 0 := by
    simp only [w, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
    ring
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hv_eq : v = (inner ℝ u v * ‖x‖⁻¹) • x := by
      have h1 : v = inner ℝ u v • (‖x‖⁻¹ • x) := sub_eq_zero.mp hw0
      exact h1.trans (smul_smul _ _ _)
    exact hnp _ hv_eq
  have hhess_w : S.hess u v = S.hess u w := by
    have hsplit : v = w + inner ℝ u v • u := by dsimp [w]; abel
    conv_lhs => rw [hsplit]
    rw [map_add, map_smul, S.hess_self hu_ne, smul_zero, add_zero]
  rw [hhess, smul_apply, real_inner_smul_left, hhess_w]
  have hsplit : v = w + inner ℝ u v • u := by dsimp [w]; abel
  have hinner_eq : inner ℝ (S.hess u w) v = inner ℝ (S.hess u w) w := by
    conv_lhs => rw [hsplit]
    rw [inner_add_right, real_inner_smul_right, real_inner_comm u (S.hess u w),
      S.hess_orth u hu w, mul_zero, add_zero]
  rw [hinner_eq]
  exact mul_pos (inv_pos.mpr hpos) (S.hess_pos u hu w hw_ne huw)

private lemma SmoothSupp.inner_grad_lt (S : SmoothSupp) {u v : E}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v) : inner ℝ v (S.grad u) < S.val v := by
  have hu_ne : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
  by_cases hneg : v = -u
  · subst hneg
    rw [inner_neg_left, real_inner_comm (S.grad u) u, S.inner_grad_self hu_ne]
    have h1 := S.pos_on_sphere u hu
    have h2 := S.pos_on_sphere (-u) (by rwa [norm_neg])
    linarith
  · have hlin : ∀ a b : ℝ, a • u + b • v = 0 → a = 0 ∧ b = 0 := by
      intro a b hab
      have h1 : a • u = (-b) • v := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hab
      have hnorm : |a| = |b| := by
        have hn := congrArg norm h1
        simp only [norm_smul, Real.norm_eq_abs, abs_neg, hu, hv, mul_one] at hn
        exact hn
      rcases abs_eq_abs.mp hnorm with h_eq | h_neg
      · by_cases hb : b = 0
        · exact ⟨by linarith, hb⟩
        · exfalso
          rw [h_eq] at hab
          have : b • (u + v) = 0 := by rw [smul_add]; exact hab
          have huv0 : u + v = 0 := (smul_eq_zero.mp this).resolve_left hb
          exact hneg (eq_neg_of_add_eq_zero_right huv0)
      · by_cases hb : b = 0
        · exact ⟨by linarith, hb⟩
        · exfalso
          rw [h_neg] at hab
          have hvu : b • (v - u) = (-b) • u + b • v := by module
          have : b • (v - u) = 0 := hvu.trans hab
          have huv0 : v - u = 0 := (smul_eq_zero.mp this).resolve_left hb
          exact huv (sub_eq_zero.mp huv0).symm
    let γ : ℝ → E := fun s => (1 - s) • u + s • v
    have hγ_ne : ∀ s : ℝ, γ s ≠ 0 := fun s hs => by
      have ⟨h1, h2⟩ := hlin (1 - s) s hs
      linarith
    have hγ_np : ∀ s : ℝ, ∀ c : ℝ, v - u ≠ c • γ s := fun s c hc => by
      have hab : (1 + c * (1 - s)) • u + (c * s - 1) • v = 0 := by
        have h1 : c • γ s - (v - u) = 0 := by rw [← hc, sub_self]
        have h2 : c • γ s - (v - u) = (1 + c * (1 - s)) • u + (c * s - 1) • v := by
          dsimp [γ]; rw [smul_add, smul_smul, smul_smul]; module
        rw [← h2]; exact h1
      have ⟨h1, h2⟩ := hlin _ _ hab
      have hc0 : c = 0 := by nlinarith
      rw [hc0] at h2; linarith
    have hγ_d : ∀ s : ℝ, HasDerivAt γ (v - u) s := fun s => by
      have h1 : HasDerivAt (fun t : ℝ => (1 - t) • u) ((-1 : ℝ) • u) s :=
        ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).smul_const u |>.congr_deriv (by simp)
      have h2 : HasDerivAt (fun t : ℝ => t • v) ((1 : ℝ) • v) s :=
        (hasDerivAt_id s).smul_const v
      exact (h1.add h2).congr_deriv (by simp [sub_eq_add_neg, add_comm])
    let f : ℝ → ℝ := fun s => S.val (γ s)
    let f' : ℝ → ℝ := fun s => inner ℝ (S.grad (γ s)) (v - u)
    have hf_d : ∀ s : ℝ, HasDerivAt f (f' s) s := fun s => by
      have hcomp := (S.hasDeriv (γ s) (hγ_ne s)).comp_hasDerivAt s (hγ_d s)
      simpa [Function.comp_def, f, f', innerSL_apply_apply] using hcomp
    have hf'_d : ∀ s : ℝ, HasDerivAt f' (inner ℝ (S.hess (γ s) (v - u)) (v - u)) s := fun s => by
      have hg := (S.grad_hasDeriv (γ s) (hγ_ne s)).comp_hasDerivAt s (hγ_d s)
      have hcomp := (innerSL ℝ (v - u)).hasFDerivAt.comp_hasDerivAt s hg
      have hfun : (innerSL ℝ (v - u) ∘ S.grad ∘ γ) = f' := by
        funext t
        change inner ℝ (v - u) (S.grad (γ t)) = inner ℝ (S.grad (γ t)) (v - u)
        exact real_inner_comm _ _
      rw [hfun] at hcomp
      exact hcomp.congr_deriv (by
        change inner ℝ (v - u) (S.hess (γ s) (v - u)) = inner ℝ (S.hess (γ s) (v - u)) (v - u)
        exact real_inner_comm _ _)
    have hf'_mono : StrictMono f' :=
      strictMono_of_deriv_pos fun s => by
        rw [(hf'_d s).deriv]
        exact S.hess_pos_of_not_parallel (hγ_ne s) (hγ_np s)
    have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
      fun s _ => (hf_d s).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' (by norm_num : (0 : ℝ) < 1)
      hf_cont (fun s _ => hf_d s)
    have hlt : f' 0 < f' c := hf'_mono hc.1
    have hf0 : f 0 = S.val u := by simp [f, γ]
    have hf1 : f 1 = S.val v := by simp [f, γ]
    have hf'0 : f' 0 = inner ℝ (S.grad u) v - S.val u := by
      simp only [f', γ, sub_zero, one_smul, zero_smul, add_zero, inner_sub_right]
      rw [S.inner_grad_self hu_ne]
    rw [hf1, hf0, sub_zero, div_one] at hslope
    rw [hslope, hf'0] at hlt
    rw [real_inner_comm]
    linarith

private def body (S : SmoothSupp) : Set E :=
  { x : E | ∀ u : E, ‖u‖ = 1 → inner ℝ u x ≤ S.val u }

private lemma SmoothSupp.grad_mem_body (S : SmoothSupp) {u : E} (hu : ‖u‖ = 1) :
    S.grad u ∈ body S := by
  intro v hv
  by_cases huv : u = v
  · subst huv
    have hu_ne : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
    rw [real_inner_comm, S.inner_grad_self hu_ne]
  · exact (S.inner_grad_lt hu hv huv).le

private lemma body_convex (S : SmoothSupp) : Convex ℝ (body S) := by
  intro x hx y hy a b ha hb hab u hu
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  calc a * inner ℝ u x + b * inner ℝ u y
      ≤ a * S.val u + b * S.val u :=
        add_le_add (mul_le_mul_of_nonneg_left (hx u hu) ha) (mul_le_mul_of_nonneg_left (hy u hu) hb)
    _ = S.val u := by rw [← add_mul, hab, one_mul]

private lemma body_closed (S : SmoothSupp) : IsClosed (body S) := by
  have heq : body S = ⋂ u : {u : E // ‖u‖ = 1}, {x : E | inner ℝ u.1 x ≤ S.val u.1} := by
    ext x; simp [body]
  rw [heq]
  exact isClosed_iInter fun u => isClosed_le (continuous_const.inner continuous_id) continuous_const

private lemma body_nonempty (S : SmoothSupp) : (body S).Nonempty := by
  refine ⟨0, fun u hu => ?_⟩
  rw [inner_zero_right]
  exact (S.pos_on_sphere u hu).le

private lemma body_compact (S : SmoothSupp) : IsCompact (body S) := by
  have hS_cpt : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere 0 1
  have hS_sub : Metric.sphere (0 : E) 1 ⊆ {x : E | x ≠ 0} := fun u hu h0 => by
    rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hu; norm_num at hu
  obtain ⟨M, hM⟩ := hS_cpt.bddAbove_image (S.val_continuousOn.mono hS_sub)
  refine Metric.isCompact_of_isClosed_isBounded (body_closed S) ?_
  refine Metric.isBounded_closedBall (x := (0 : E)) (r := max M 0) |>.subset fun x hx => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  by_cases hx0 : x = 0
  · subst hx0; simp
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let u : E := ‖x‖⁻¹ • x
    have hu : ‖u‖ = 1 := by
      simp only [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
      exact inv_mul_cancel₀ hpos.ne'
    have hle := hx u hu
    have hdot : inner ℝ u x = ‖x‖ := by
      simp only [u, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [hpos.ne']
    have hM' : S.val u ≤ M := hM ⟨u, by simpa [Metric.mem_sphere, dist_zero_right] using hu, rfl⟩
    exact le_trans (by linarith) (le_max_left M 0)

private lemma supp_body (S : SmoothSupp) {u : E} (hu : ‖u‖ = 1) :
    supp (body S) u = S.val u := by
  have hu_ne : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
  apply le_antisymm
  · exact supp_le (body_nonempty S) fun x hx => hx u hu
  · have hle := inner_le_supp (body_compact S) (x := u) (S.grad_mem_body hu)
    rwa [real_inner_comm, S.inner_grad_self hu_ne] at hle

private lemma exists_radial_grad_of_mem_interior (S : SmoothSupp) {y : E}
    (hy : y ∈ interior (body S)) (hy0 : y ≠ 0) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ u : E, ‖u‖ = 1 ∧ y = r • S.grad u := by
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  let T : Set ℝ := {t : ℝ | 0 ≤ t ∧ t • y ∈ body S}
  have h1_mem : (1 : ℝ) ∈ T := ⟨by norm_num, by rw [one_smul]; exact interior_subset hy⟩
  have hT_closed : IsClosed T :=
    isClosed_Ici.inter ((body_closed S).preimage (continuous_id.smul continuous_const))
  obtain ⟨R, hR⟩ := (body_compact S).isBounded.subset_closedBall (0 : E)
  have hT_bdd : BddAbove T := by
    refine ⟨max R 0 / ‖y‖, fun t ht => ?_⟩
    have hmem : ‖t • y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR ht.2
    rw [norm_smul, Real.norm_of_nonneg ht.1] at hmem
    rw [le_div_iff₀ hy_pos]
    exact hmem.trans (le_max_left R 0)
  let t₀ : ℝ := sSup T
  have ht₀_mem : t₀ ∈ T := hT_closed.csSup_mem ⟨1, h1_mem⟩ hT_bdd
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
  have ht₀_gt : 1 < t₀ := by
    let t₁ : ℝ := 1 + δ / (2 * ‖y‖)
    have ht₁_mem : t₁ ∈ T := by
      refine ⟨by positivity, interior_subset (hball ?_)⟩
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : t₁ • y - y = (δ / (2 * ‖y‖)) • y := by dsimp [t₁]; module
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
      have : δ / (2 * ‖y‖) * ‖y‖ = δ / 2 := by field_simp [hy_pos.ne']
      linarith
    have hle : t₁ ≤ t₀ := le_csSup hT_bdd ht₁_mem
    have : 1 < t₁ := by dsimp [t₁]; linarith [div_pos hδ (by positivity : 0 < 2 * ‖y‖)]
    linarith
  let p : E := t₀ • y
  have hp_body : p ∈ body S := ht₀_mem.2
  have hex_u : ∃ u : E, ‖u‖ = 1 ∧ inner ℝ u p = S.val u := by
    by_contra hno
    push Not at hno
    have hlt : ∀ u : E, ‖u‖ = 1 → 0 < S.val u - inner ℝ u p := fun u hu =>
      sub_pos.mpr (lt_of_le_of_ne (hp_body u hu) (hno u hu))
    have hS_cpt : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere 0 1
    have hS_ne : (Metric.sphere (0 : E) 1).Nonempty :=
      ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by simp⟩
    have hS_sub : Metric.sphere (0 : E) 1 ⊆ {x : E | x ≠ 0} := fun u hu h0 => by
      rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hu; norm_num at hu
    have hcont : ContinuousOn (fun u : E => S.val u - inner ℝ u p) (Metric.sphere (0 : E) 1) :=
      (S.val_continuousOn.mono hS_sub).sub (continuous_id.inner continuous_const).continuousOn
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := hS_cpt.exists_isMinOn hS_ne hcont
    have hu₀ : ‖u₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu₀_mem
    let m : ℝ := S.val u₀ - inner ℝ u₀ p
    have hm : 0 < m := hlt u₀ hu₀
    let ε : ℝ := m / (2 * ‖y‖)
    have hε : 0 < ε := div_pos hm (by positivity)
    have ht_mem : t₀ + ε ∈ T := by
      refine ⟨by linarith, fun u hu => ?_⟩
      have hm_le : m ≤ S.val u - inner ℝ u p :=
        hu₀_min (by simpa [Metric.mem_sphere, dist_zero_right] using hu)
      have harg : (t₀ + ε) • y = p + ε • y := by dsimp [p]; rw [add_smul]
      have hsm : inner ℝ u (ε • y) = ε * inner ℝ u y := real_inner_smul_right u y ε
      rw [harg, inner_add_right, hsm]
      have hcs : inner ℝ u y ≤ ‖y‖ := by
        have h := abs_real_inner_le_norm u y
        rw [hu, one_mul] at h
        exact le_trans (le_abs_self _) h
      have hεy : ε * inner ℝ u y ≤ m / 2 := by
        calc ε * inner ℝ u y ≤ ε * ‖y‖ := mul_le_mul_of_nonneg_left hcs hε.le
          _ = m / 2 := by dsimp [ε]; field_simp [hy_pos.ne']
      linarith only [hm, hm_le, hεy]
    have hle := le_csSup hT_bdd ht_mem
    linarith
  obtain ⟨u, hu, hup⟩ := hex_u
  have hu_ne : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
  have hp_eq : p = S.grad u := by
    let φ : E → ℝ := fun x => S.val x - inner ℝ p x
    have hmin : IsLocalMin φ u := by
      refine Filter.Eventually.of_forall fun x => ?_
      change S.val u - inner ℝ p u ≤ S.val x - inner ℝ p x
      have h0 : S.val u - inner ℝ p u = 0 := by rw [real_inner_comm, hup, sub_self]
      rw [h0, sub_nonneg]
      by_cases hx : x = 0
      · subst hx; simp [S.val_zero]
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
        let w : E := ‖x‖⁻¹ • x
        have hw : ‖w‖ = 1 := by
          simp only [w, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le)]
          exact inv_mul_cancel₀ hx_pos.ne'
        have hxw : x = ‖x‖ • w := by simp only [w, smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
        rw [hxw, S.pos_hom ‖x‖ hx_pos.le w, real_inner_smul_right, real_inner_comm]
        exact mul_le_mul_of_nonneg_left (hp_body w hw) hx_pos.le
    have hφ_d : HasFDerivAt φ (innerSL ℝ (S.grad u) - innerSL ℝ p) u :=
      (S.hasDeriv u hu_ne).sub (innerSL ℝ p).hasFDerivAt
    have hfd0 : innerSL ℝ (S.grad u) - innerSL ℝ p = 0 := by
      rw [← hφ_d.fderiv]
      exact hmin.fderiv_eq_zero
    have hzero : inner ℝ (S.grad u - p) (S.grad u - p) = 0 := by
      have hv := congrArg (fun L : E →L[ℝ] ℝ => L (S.grad u - p)) hfd0
      simp only [sub_apply, zero_apply, innerSL_apply_apply, ← inner_sub_left] at hv
      exact hv
    rw [real_inner_self_eq_norm_sq] at hzero
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))).symm
  refine ⟨t₀⁻¹, ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ ht₀_gt⟩, u, hu, ?_⟩
  rw [← hp_eq]
  dsimp [p]
  rw [smul_smul, inv_mul_cancel₀ (by linarith), one_smul]

private lemma toLp2_apply (f : Fin 3 → ℝ) (i : Fin 3) : (WithLp.toLp 2 f) i = f i := rfl

private noncomputable def sph (θ φ : ℝ) : E :=
  WithLp.toLp 2 ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

private noncomputable def eθ (θ φ : ℝ) : E :=
  WithLp.toLp 2 ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ]

private noncomputable def eφ (φ : ℝ) : E :=
  WithLp.toLp 2 ![-Real.sin φ, Real.cos φ, 0]

private lemma sph_norm (θ φ : ℝ) : ‖sph θ φ‖ = 1 := by
  have hsq : ‖sph θ φ‖ ^ 2 = 1 := by
    rw [norm_sq_fin3]
    simp only [sph, toLp2_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h1 := Real.sin_sq_add_cos_sq θ
    have h2 := Real.sin_sq_add_cos_sq φ
    linear_combination (Real.sin θ ^ 2) * h2 + h1
  nlinarith [norm_nonneg (sph θ φ)]

private lemma sph_ne_zero (θ φ : ℝ) : sph θ φ ≠ 0 := by
  intro h; have := sph_norm θ φ; rw [h, norm_zero] at this; norm_num at this

private lemma eθ_norm (θ φ : ℝ) : ‖eθ θ φ‖ = 1 := by
  have hsq : ‖eθ θ φ‖ ^ 2 = 1 := by
    rw [norm_sq_fin3]
    simp only [eθ, toLp2_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h1 := Real.sin_sq_add_cos_sq θ
    have h2 := Real.sin_sq_add_cos_sq φ
    linear_combination (Real.cos θ ^ 2) * h2 + h1
  nlinarith [norm_nonneg (eθ θ φ)]

private lemma eφ_norm (φ : ℝ) : ‖eφ φ‖ = 1 := by
  have hsq : ‖eφ φ‖ ^ 2 = 1 := by
    rw [norm_sq_fin3]
    simp only [eφ, toLp2_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h2 := Real.sin_sq_add_cos_sq φ
    linarith
  nlinarith [norm_nonneg (eφ φ)]

private lemma sph_inner_eθ (θ φ : ℝ) : inner ℝ (sph θ φ) (eθ θ φ) = 0 := by
  rw [inner_fin3]
  simp only [sph, eθ, toLp2_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h2 := Real.sin_sq_add_cos_sq φ
  linear_combination (Real.sin θ * Real.cos θ) * h2

private lemma sph_inner_eφ (θ φ : ℝ) : inner ℝ (sph θ φ) (eφ φ) = 0 := by
  rw [inner_fin3]
  simp only [sph, eφ, toLp2_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma eθ_inner_eφ (θ φ : ℝ) : inner ℝ (eθ θ φ) (eφ φ) = 0 := by
  rw [inner_fin3]
  simp only [eθ, eφ, toLp2_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma unit_sphere_dichotomy {u : E} (hu : ‖u‖ = 1) :
    u = WithLp.toLp 2 ![0, 0, 1] ∨
    u = WithLp.toLp 2 ![0, 0, -1] ∨
    (∃ θ ∈ Set.Ioo (0 : ℝ) Real.pi, u = sph θ 0) ∨
    (∃ θ ∈ Set.Ioo (0 : ℝ) Real.pi, ∃ φ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi), u = sph θ φ) := by
  have hsq : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    have := norm_sq_fin3 u; rw [hu, one_pow] at this; linarith
  by_cases hxy : u 0 ^ 2 + u 1 ^ 2 = 0
  · have hx0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    have hy0 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    have hz2 : u 2 ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.mp hz2 with hz | hz
    · left; ext i; fin_cases i <;> simp [hx0, hy0, hz]
    · right; left; ext i; fin_cases i <;> simp [hx0, hy0, hz]
  · have hxy_pos : 0 < u 0 ^ 2 + u 1 ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm hxy)
    let ρ : ℝ := Real.sqrt (u 0 ^ 2 + u 1 ^ 2)
    have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hxy_pos
    have hρ_sq : ρ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := Real.sq_sqrt hxy_pos.le
    have hz_gt : -1 < u 2 := by nlinarith [sq_nonneg (u 2)]
    have hz_lt : u 2 < 1 := by nlinarith [sq_nonneg (u 2)]
    let θ : ℝ := Real.arccos (u 2)
    have hθ_pos : 0 < θ := Real.arccos_pos.mpr hz_lt
    have hθ_lt : θ < Real.pi := Real.arccos_lt_pi.mpr hz_gt
    have hcos_θ : Real.cos θ = u 2 := Real.cos_arccos hz_gt.le hz_lt.le
    have hsin_θ : Real.sin θ = ρ := by
      rw [Real.sin_arccos]
      have h1 : 1 - u 2 ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by linarith
      rw [h1]
    let a : ℝ := u 0 / ρ
    let b : ℝ := u 1 / ρ
    have hab : a ^ 2 + b ^ 2 = 1 := by
      dsimp [a, b]; field_simp [hρ_pos.ne']; linarith
    rcases lt_trichotomy b 0 with hb_neg | hb_zero | hb_pos
    · right; right; right
      have ha_gt : -1 < a := by nlinarith [sq_nonneg a, sq_nonneg b]
      have ha_lt : a < 1 := by nlinarith [sq_nonneg a, sq_nonneg b]
      let φ : ℝ := 2 * Real.pi - Real.arccos a
      have hα_pos : 0 < Real.arccos a := Real.arccos_pos.mpr ha_lt
      have hα_lt : Real.arccos a < Real.pi := Real.arccos_lt_pi.mpr ha_gt
      refine ⟨θ, ⟨hθ_pos, hθ_lt⟩, φ, ⟨by linarith, by linarith⟩, ?_⟩
      have hcos_φ : Real.cos φ = a := by
        dsimp [φ]; rw [Real.cos_two_pi_sub, Real.cos_arccos ha_gt.le ha_lt.le]
      have hsin_φ : Real.sin φ = b := by
        dsimp [φ]; rw [Real.sin_two_pi_sub, Real.sin_arccos]
        have h1 : 1 - a ^ 2 = (-b) ^ 2 := by linarith
        rw [h1, Real.sqrt_sq (by linarith)]; ring
      ext i; fin_cases i
      · simp [sph, hsin_θ, hcos_φ]
        dsimp [a]; field_simp [hρ_pos.ne']
      · simp [sph, hsin_θ, hsin_φ]
        dsimp [b]; field_simp [hρ_pos.ne']
      · simp [sph, hcos_θ]
    · have ha2 : a ^ 2 = 1 := by rw [hb_zero] at hab; linarith
      have hu1 : u 1 = 0 := by
        have : u 1 / ρ = 0 := hb_zero
        exact (div_eq_zero_iff.mp this).resolve_right hρ_pos.ne'
      rcases sq_eq_one_iff.mp ha2 with ha1 | ha1
      · right; right; left
        refine ⟨θ, ⟨hθ_pos, hθ_lt⟩, ?_⟩
        ext i; fin_cases i
        · simp [sph, hsin_θ]
          have : u 0 / ρ = 1 := ha1
          exact ((div_eq_one_iff_eq hρ_pos.ne').mp this)
        · simp [sph, hu1]
        · simp [sph, hcos_θ]
      · right; right; right
        refine ⟨θ, ⟨hθ_pos, hθ_lt⟩, Real.pi, ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩, ?_⟩
        ext i; fin_cases i
        · simp [sph, hsin_θ]
          have hdiv : u 0 / ρ = -1 := ha1
          have hmul := (div_eq_iff hρ_pos.ne').mp hdiv
          linarith only [hmul]
        · simp [sph, hu1]
        · simp [sph, hcos_θ]
    · right; right; right
      have ha_gt : -1 < a := by nlinarith [sq_nonneg a, sq_nonneg b]
      have ha_lt : a < 1 := by nlinarith [sq_nonneg a, sq_nonneg b]
      let φ : ℝ := Real.arccos a
      have hφ_pos : 0 < φ := Real.arccos_pos.mpr ha_lt
      have hφ_lt : φ < Real.pi := Real.arccos_lt_pi.mpr ha_gt
      refine ⟨θ, ⟨hθ_pos, hθ_lt⟩, φ, ⟨hφ_pos, by linarith [Real.pi_pos]⟩, ?_⟩
      have hcos_φ : Real.cos φ = a := Real.cos_arccos ha_gt.le ha_lt.le
      have hsin_φ : Real.sin φ = b := by
        dsimp [φ]; rw [Real.sin_arccos]
        have h1 : 1 - a ^ 2 = b ^ 2 := by linarith
        rw [h1, Real.sqrt_sq hb_pos.le]
      ext i; fin_cases i
      · simp [sph, hsin_θ, hcos_φ]
        dsimp [a]; field_simp [hρ_pos.ne']
      · simp [sph, hsin_θ, hsin_φ]
        dsimp [b]; field_simp [hρ_pos.ne']
      · simp [sph, hcos_θ]

private noncomputable def det3 (a b c : E) : ℝ :=
  (Matrix.of fun i (j : Fin 3) => match j with | 0 => a i | 1 => b i | 2 => c i).det

private lemma det3_eq_frame_det (θ φ : ℝ) (v₀ v₁ v₂ : E) :
    det3 v₀ v₁ v₂ =
      (Matrix.of fun i (j : Fin 3) =>
        let e : E := match i with | 0 => sph θ φ | 1 => eθ θ φ | 2 => eφ φ
        let v : E := match j with | 0 => v₀ | 1 => v₁ | 2 => v₂
        inner ℝ e v).det := by
  let Q : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j => match j with | 0 => sph θ φ i | 1 => eθ θ φ i | 2 => eφ φ i
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j => match j with | 0 => v₀ i | 1 => v₁ i | 2 => v₂ i
  let C : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j =>
      let e : E := match i with | 0 => sph θ φ | 1 => eθ θ φ | 2 => eφ φ
      let v : E := match j with | 0 => v₀ | 1 => v₁ | 2 => v₂
      inner ℝ e v
  have h1 := Real.sin_sq_add_cos_sq θ
  have h2 := Real.sin_sq_add_cos_sq φ
  have hQ_det : Q.det = 1 := by
    rw [Matrix.det_fin_three]
    simp only [Q, Matrix.of_apply, sph, eθ, eφ, toLp2_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (Real.sin θ ^ 2 + Real.cos θ ^ 2) * h2 + h1
  have hQQT : Q * Q.transpose = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [Q, sph, eθ, eφ]
    · linear_combination Real.cos φ ^ 2 * h1 + h2
    · linear_combination Real.cos φ * Real.sin φ * h1
    · ring
    · linear_combination Real.cos φ * Real.sin φ * h1
    · linear_combination Real.sin φ ^ 2 * h1 + h2
    · ring
    · ring
    · ring
    · linear_combination h1
  have hC : C = Q.transpose * M := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp only [Q, C, M, Matrix.of_apply, Matrix.transpose_apply, inner_fin3]
  have hmul : Q * C = M := by
    rw [hC, ← Matrix.mul_assoc, hQQT, Matrix.one_mul]
  change M.det = C.det
  rw [← hmul, Matrix.det_mul, hQ_det, one_mul]

private def Ω : Set E :=
  {p : E | 0 < p 0 ∧ p 0 < 1 ∧ 0 < p 1 ∧ p 1 < Real.pi ∧ 0 < p 2 ∧ p 2 < 2 * Real.pi}

private def M_merid : Set E :=
  {p : E | 0 < p 0 ∧ p 0 < 1 ∧ 0 < p 1 ∧ p 1 < Real.pi ∧ p 2 = 0}

private lemma Ω_measurable : MeasurableSet Ω := by
  have hc : ∀ i : Fin 3, Measurable (fun p : E => p i) := fun i => (EuclideanSpace.proj i).continuous.measurable
  have h1 : MeasurableSet {p : E | (0 : ℝ) < p 0} := measurableSet_lt measurable_const (hc 0)
  have h2 : MeasurableSet {p : E | p 0 < 1} := measurableSet_lt (hc 0) measurable_const
  have h3 : MeasurableSet {p : E | (0 : ℝ) < p 1} := measurableSet_lt measurable_const (hc 1)
  have h4 : MeasurableSet {p : E | p 1 < Real.pi} := measurableSet_lt (hc 1) measurable_const
  have h5 : MeasurableSet {p : E | (0 : ℝ) < p 2} := measurableSet_lt measurable_const (hc 2)
  have h6 : MeasurableSet {p : E | p 2 < 2 * Real.pi} := measurableSet_lt (hc 2) measurable_const
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))

private lemma M_merid_measurable : MeasurableSet M_merid := by
  have hc : ∀ i : Fin 3, Measurable (fun p : E => p i) := fun i => (EuclideanSpace.proj i).continuous.measurable
  have h1 : MeasurableSet {p : E | (0 : ℝ) < p 0} := measurableSet_lt measurable_const (hc 0)
  have h2 : MeasurableSet {p : E | p 0 < 1} := measurableSet_lt (hc 0) measurable_const
  have h3 : MeasurableSet {p : E | (0 : ℝ) < p 1} := measurableSet_lt measurable_const (hc 1)
  have h4 : MeasurableSet {p : E | p 1 < Real.pi} := measurableSet_lt (hc 1) measurable_const
  have h5 : MeasurableSet {p : E | p 2 = 0} := measurableSet_eq_fun (hc 2) measurable_const
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

private lemma Ω_subset_ball : Ω ⊆ Metric.closedBall (0 : E) 10 := by
  intro p hp
  rw [Metric.mem_closedBall, dist_zero_right]
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hsq : ‖p‖ ^ 2 ≤ 10 ^ 2 := by
    rw [norm_sq_fin3]
    nlinarith [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2, hpi]
  nlinarith [norm_nonneg p]

private noncomputable def sphMap (p : E) : E := sph (p 1) (p 2)

private noncomputable def sphMap' (p : E) : E →L[ℝ] E :=
  (EuclideanSpace.proj (1 : Fin 3)).smulRight (eθ (p 1) (p 2)) +
    (EuclideanSpace.proj (2 : Fin 3)).smulRight (Real.sin (p 1) • eφ (p 2))

private lemma sphMap_hasFDerivAt (p : E) : HasFDerivAt sphMap (sphMap' p) p := by
  have hp1 : HasFDerivAt (fun q : E => q 1) (EuclideanSpace.proj (1 : Fin 3) : E →L[ℝ] ℝ) p :=
    ((EuclideanSpace.proj (1 : Fin 3) : E →L[ℝ] ℝ).hasFDerivAt (x := p)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
  have hp2 : HasFDerivAt (fun q : E => q 2) (EuclideanSpace.proj (2 : Fin 3) : E →L[ℝ] ℝ) p :=
    ((EuclideanSpace.proj (2 : Fin 3) : E →L[ℝ] ℝ).hasFDerivAt (x := p)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
  have hsin1 := (Real.hasDerivAt_sin (p 1)).comp_hasFDerivAt p hp1
  have hcos1 := (Real.hasDerivAt_cos (p 1)).comp_hasFDerivAt p hp1
  have hsin2 := (Real.hasDerivAt_sin (p 2)).comp_hasFDerivAt p hp2
  have hcos2 := (Real.hasDerivAt_cos (p 2)).comp_hasFDerivAt p hp2
  let e0 : E := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let e1 : E := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  let e2 : E := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hsum := (((hsin1.mul hcos2).smul_const e0).add ((hsin1.mul hsin2).smul_const e1)).add
    (hcos1.smul_const e2)
  have hsum' : HasFDerivAt sphMap _ p :=
    hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => by
      ext i; fin_cases i <;> simp [sphMap, sph, e0, e1, e2])
  refine hsum'.congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro v; ext i
  fin_cases i <;> simp [sphMap', eθ, eφ, e0, e1, e2] <;> ring

private noncomputable def Ψ (S : SmoothSupp) (p : E) : E :=
  p 0 • S.grad (sph (p 1) (p 2))

private noncomputable def Ψ' (S : SmoothSupp) (p : E) : E →L[ℝ] E :=
  (EuclideanSpace.proj (0 : Fin 3)).smulRight (S.grad (sph (p 1) (p 2))) +
    p 0 • ((S.hess (sph (p 1) (p 2))).comp (sphMap' p))

private lemma Ψ_hasFDerivAt (S : SmoothSupp) (p : E) : HasFDerivAt (Ψ S) (Ψ' S p) p := by
  have hp0 : HasFDerivAt (fun q : E => q 0) (EuclideanSpace.proj (0 : Fin 3) : E →L[ℝ] ℝ) p :=
    ((EuclideanSpace.proj (0 : Fin 3) : E →L[ℝ] ℝ).hasFDerivAt (x := p)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
  have hgrad := (S.grad_hasDeriv (sph (p 1) (p 2)) (sph_ne_zero (p 1) (p 2))).comp p (sphMap_hasFDerivAt p)
  have hsmul := hp0.smul hgrad
  refine hsmul.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp only [Ψ', add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, Function.comp_apply,
    sphMap]
  abel

private lemma Ψ_det_formula (S : SmoothSupp) (p : E) :
    (Ψ' S p).det =
      p 0 ^ 2 * Real.sin (p 1) * S.val (sph (p 1) (p 2)) *
        det3 (sph (p 1) (p 2))
          (S.hess (sph (p 1) (p 2)) (eθ (p 1) (p 2)))
          (S.hess (sph (p 1) (p 2)) (eφ (p 2))) := by
  let u := sph (p 1) (p 2)
  let t1 := eθ (p 1) (p 2)
  let t2 := eφ (p 2)
  have hu : ‖u‖ = 1 := sph_norm (p 1) (p 2)
  have hu_ne : u ≠ 0 := sph_ne_zero (p 1) (p 2)
  have hcol0 : Ψ' S p (EuclideanSpace.single (0 : Fin 3) 1) = S.grad u := by
    simp [Ψ', sphMap', u]
  have hcol1 : Ψ' S p (EuclideanSpace.single (1 : Fin 3) 1) = p 0 • S.hess u t1 := by
    simp [Ψ', sphMap', u, t1]
  have hcol2 : Ψ' S p (EuclideanSpace.single (2 : Fin 3) 1) =
      (p 0 * Real.sin (p 1)) • S.hess u t2 := by
    simp [Ψ', sphMap', u, t2, map_smul, smul_smul]
  have hdet_eq : (Ψ' S p).det =
      det3 (S.grad u) (p 0 • S.hess u t1) ((p 0 * Real.sin (p 1)) • S.hess u t2) := by
    rw [clm_det_fin3]
    unfold det3
    congr 1; ext i j; fin_cases j
    · simp [hcol0]
    · simp [hcol1]
    · simp [hcol2]
  rw [hdet_eq, det3_eq_frame_det (p 1) (p 2), det3_eq_frame_det (p 1) (p 2)]
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.of_apply, real_inner_smul_right, u, t1, t2]
  have h00 : inner ℝ (sph (p 1) (p 2)) (S.grad (sph (p 1) (p 2))) = S.val (sph (p 1) (p 2)) := by
    rw [real_inner_comm]; exact S.inner_grad_self hu_ne
  have h01 : inner ℝ (sph (p 1) (p 2)) (S.hess (sph (p 1) (p 2)) (eθ (p 1) (p 2))) = 0 :=
    S.hess_orth _ hu _
  have h02 : inner ℝ (sph (p 1) (p 2)) (S.hess (sph (p 1) (p 2)) (eφ (p 2))) = 0 :=
    S.hess_orth _ hu _
  have huu : inner ℝ (sph (p 1) (p 2)) (sph (p 1) (p 2)) = 1 := by
    rw [real_inner_self_eq_norm_sq, sph_norm]; norm_num
  have h10 : inner ℝ (eθ (p 1) (p 2)) (sph (p 1) (p 2)) = 0 := by
    rw [real_inner_comm]; exact sph_inner_eθ (p 1) (p 2)
  have h20 : inner ℝ (eφ (p 2)) (sph (p 1) (p 2)) = 0 := by
    rw [real_inner_comm]; exact sph_inner_eφ (p 1) (p 2)
  rw [h00, h01, h02, huu, h10, h20]
  ring

private lemma det3_hess_pos (S : SmoothSupp) (θ φ : ℝ) :
    0 < det3 (sph θ φ) (S.hess (sph θ φ) (eθ θ φ)) (S.hess (sph θ φ) (eφ φ)) := by
  let u := sph θ φ
  let t1 := eθ θ φ
  let t2 := eφ φ
  have hu : ‖u‖ = 1 := sph_norm θ φ
  have ht1_ne : t1 ≠ 0 := by
    intro h; have h1 : ‖t1‖ = 1 := eθ_norm θ φ; rw [h, norm_zero] at h1; norm_num at h1
  have hu_t1 : inner ℝ u t1 = 0 := sph_inner_eθ θ φ
  have hu_t2 : inner ℝ u t2 = 0 := sph_inner_eφ θ φ
  have ht1_t2 : inner ℝ t1 t2 = 0 := eθ_inner_eφ θ φ
  let a : ℝ := inner ℝ (S.hess u t1) t1
  let b : ℝ := inner ℝ (S.hess u t1) t2
  let c : ℝ := inner ℝ (S.hess u t2) t2
  have ha : 0 < a := S.hess_pos u hu t1 ht1_ne hu_t1
  have hsym : inner ℝ (S.hess u t2) t1 = b := by
    rw [real_inner_comm, ← S.hess_symm u hu t1 t2 hu_t1 hu_t2]
  have hdet : det3 u (S.hess u t1) (S.hess u t2) = a * c - b ^ 2 := by
    rw [det3_eq_frame_det θ φ, Matrix.det_fin_three]
    simp only [Matrix.of_apply]
    have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
    have h10 : inner ℝ t1 u = 0 := by rw [real_inner_comm]; exact hu_t1
    have h20 : inner ℝ t2 u = 0 := by rw [real_inner_comm]; exact hu_t2
    have h01 : inner ℝ u (S.hess u t1) = 0 := S.hess_orth u hu t1
    have h02 : inner ℝ u (S.hess u t2) = 0 := S.hess_orth u hu t2
    have h11 : inner ℝ t1 (S.hess u t1) = a := real_inner_comm _ _
    have h22 : inner ℝ t2 (S.hess u t2) = c := real_inner_comm _ _
    have h12 : inner ℝ t1 (S.hess u t2) = b := by rw [real_inner_comm]; exact hsym
    have h21 : inner ℝ t2 (S.hess u t1) = b := real_inner_comm _ _
    rw [huu, h10, h20, h01, h02, h11, h22, h12, h21]
    ring
  rw [hdet]
  let w : E := (-b) • t1 + a • t2
  have huw : inner ℝ u w = 0 := by
    simp only [w, inner_add_right, real_inner_smul_right, hu_t1, hu_t2]; ring
  have hw_ne : w ≠ 0 := by
    intro hw0
    have ht2 : ‖t2‖ = 1 := eφ_norm φ
    have hdot := congrArg (fun z : E => inner ℝ t2 z) hw0
    simp only [w, inner_add_right, real_inner_smul_right, inner_zero_right,
      real_inner_comm t1 t2, ht1_t2, real_inner_self_eq_norm_sq, ht2] at hdot
    linarith
  have hpos := S.hess_pos u hu w hw_ne huw
  have hexp : inner ℝ (S.hess u w) w = a * (a * c - b ^ 2) := by
    simp only [w, map_add, map_smul, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right]
    rw [hsym]
    dsimp [a, b, c]
    ring
  rw [hexp] at hpos
  nlinarith

private lemma Ψ_det_pos_on_Ω (S : SmoothSupp) {p : E} (hp : p ∈ Ω) : 0 < (Ψ' S p).det := by
  rw [Ψ_det_formula]
  have hr : 0 < p 0 ^ 2 := sq_pos_of_pos hp.1
  have hsin : 0 < Real.sin (p 1) := Real.sin_pos_of_pos_of_lt_pi hp.2.2.1 hp.2.2.2.1
  have hval : 0 < S.val (sph (p 1) (p 2)) := S.pos_on_sphere _ (sph_norm _ _)
  have hdet := det3_hess_pos S (p 1) (p 2)
  positivity

private lemma radial_grad_inj (S : SmoothSupp) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {u₁ u₂ : E} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (heq : r₁ • S.grad u₁ = r₂ • S.grad u₂) : r₁ = r₂ ∧ u₁ = u₂ := by
  have hu₁_ne : u₁ ≠ 0 := by intro h; rw [h, norm_zero] at hu₁; norm_num at hu₁
  have hu₂_ne : u₂ ≠ 0 := by intro h; rw [h, norm_zero] at hu₂; norm_num at hu₂
  have hu_eq : u₁ = u₂ := by
    by_contra hne
    have h1 := congrArg (fun z : E => inner ℝ u₁ z) heq
    simp only [real_inner_smul_right, real_inner_comm (S.grad u₁) u₁, S.inner_grad_self hu₁_ne] at h1
    have hlt1 : r₁ * S.val u₁ < r₂ * S.val u₁ := by
      rw [h1]; exact mul_lt_mul_of_pos_left (S.inner_grad_lt hu₂ hu₁ (Ne.symm hne)) hr₂
    have hr12 : r₁ < r₂ := lt_of_mul_lt_mul_right hlt1 (S.pos_on_sphere u₁ hu₁).le
    have h2 := congrArg (fun z : E => inner ℝ u₂ z) heq
    simp only [real_inner_smul_right, real_inner_comm (S.grad u₂) u₂, S.inner_grad_self hu₂_ne] at h2
    have hlt2 : r₂ * S.val u₂ < r₁ * S.val u₂ := by
      rw [← h2]; exact mul_lt_mul_of_pos_left (S.inner_grad_lt hu₁ hu₂ hne) hr₁
    have hr21 : r₂ < r₁ := lt_of_mul_lt_mul_right hlt2 (S.pos_on_sphere u₂ hu₂).le
    linarith
  subst hu_eq
  have h1 := congrArg (fun z : E => inner ℝ u₁ z) heq
  simp only [real_inner_smul_right, real_inner_comm (S.grad u₁) u₁, S.inner_grad_self hu₁_ne] at h1
  exact ⟨mul_right_cancel₀ (S.pos_on_sphere u₁ hu₁).ne' h1, rfl⟩

private lemma Ψ_injOn_Ω (S : SmoothSupp) : Set.InjOn (Ψ S) Ω := by
  intro p hp q hq heq
  have ⟨hr, hsph⟩ := radial_grad_inj S hp.1 hq.1 (sph_norm _ _) (sph_norm _ _) heq
  have hcos_θ : Real.cos (p 1) = Real.cos (q 1) := by
    have h := congrArg (fun z : E => z 2) hsph
    simpa [sph] using h
  have hθ : p 1 = q 1 := Real.strictAntiOn_cos.injOn ⟨hp.2.2.1.le, hp.2.2.2.1.le⟩
    ⟨hq.2.2.1.le, hq.2.2.2.1.le⟩ hcos_θ
  have hsin_pos : 0 < Real.sin (p 1) := Real.sin_pos_of_pos_of_lt_pi hp.2.2.1 hp.2.2.2.1
  have hcos_φ : Real.cos (p 2) = Real.cos (q 2) := by
    have h := congrArg (fun z : E => z 0) hsph
    simp only [sph, toLp2_apply, Matrix.cons_val_zero, hθ] at h
    exact mul_left_cancel₀ (by rw [← hθ]; exact hsin_pos.ne') h
  have hsin_φ : Real.sin (p 2) = Real.sin (q 2) := by
    have h := congrArg (fun z : E => z 1) hsph
    simp only [sph, toLp2_apply, Matrix.cons_val_one, hθ] at h
    exact mul_left_cancel₀ (by rw [← hθ]; exact hsin_pos.ne') h
  have hφ : p 2 = q 2 := by
    by_contra hne
    have hcos_diff : Real.cos (p 2 - q 2) = 1 := by
      rw [Real.cos_sub, hcos_φ, hsin_φ]
      nlinarith [Real.sin_sq_add_cos_sq (q 2)]
    have hbad : ∀ d : ℝ, 0 < d → d < 2 * Real.pi → Real.cos d ≠ 1 := fun d hd0 hd2 h1 => by
      by_cases hpi : d ≤ Real.pi
      · have := Real.strictAntiOn_cos.injOn ⟨le_rfl, Real.pi_pos.le⟩ ⟨hd0.le, hpi⟩
          (by rw [Real.cos_zero, h1])
        linarith
      · have hd' : 2 * Real.pi - d ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
        have hcos' : Real.cos (2 * Real.pi - d) = 1 := by rw [Real.cos_two_pi_sub, h1]
        have := Real.strictAntiOn_cos.injOn ⟨le_rfl, Real.pi_pos.le⟩ hd'
          (by rw [Real.cos_zero, hcos'])
        linarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hbad (q 2 - p 2) (by linarith) (by linarith [hp.2.2.2.2.1, hq.2.2.2.2.2])
        (by rw [← Real.cos_neg]; simpa using hcos_diff)
    · exact hbad (p 2 - q 2) (by linarith) (by linarith [hp.2.2.2.2.2, hq.2.2.2.2.1]) hcos_diff
  ext i; fin_cases i
  · exact hr
  · exact hθ
  · exact hφ

private lemma Ψ_injOn_M (S : SmoothSupp) : Set.InjOn (Ψ S) M_merid := by
  intro p hp q hq heq
  have ⟨hr, hsph⟩ := radial_grad_inj S hp.1 hq.1 (sph_norm _ _) (sph_norm _ _) heq
  have hcos_θ : Real.cos (p 1) = Real.cos (q 1) := by
    have h := congrArg (fun z : E => z 2) hsph
    simpa [sph] using h
  have hθ : p 1 = q 1 := Real.strictAntiOn_cos.injOn ⟨hp.2.2.1.le, hp.2.2.2.1.le⟩
    ⟨hq.2.2.1.le, hq.2.2.2.1.le⟩ hcos_θ
  ext i; fin_cases i
  · exact hr
  · exact hθ
  · exact hp.2.2.2.2.trans hq.2.2.2.2.symm

private lemma volume_span_singleton_zero (v : E) :
    volume ((Submodule.span ℝ ({v} : Set E) : Submodule ℝ E) : Set E) = 0 := by
  refine Measure.addHaar_submodule volume _ ?_
  intro htop
  have h0 : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ Submodule.span ℝ ({v} : Set E) := by
    rw [htop]; trivial
  have h1 : EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∈ Submodule.span ℝ ({v} : Set E) := by
    rw [htop]; trivial
  obtain ⟨c0, hc0⟩ := Submodule.mem_span_singleton.mp h0
  obtain ⟨c1, hc1⟩ := Submodule.mem_span_singleton.mp h1
  have hv0 : c0 * v 0 = 1 := by
    have h := congrArg (fun z : E => z 0) hc0; simpa using h
  have hv1 : c0 * v 1 = 0 := by
    have h := congrArg (fun z : E => z 1) hc0; simpa using h
  have hw0 : c1 * v 0 = 0 := by
    have h := congrArg (fun z : E => z 0) hc1; simpa using h
  have hw1 : c1 * v 1 = 1 := by
    have h := congrArg (fun z : E => z 1) hc1; simpa using h
  have hprod : (c0 * v 0) * (c1 * v 1) = (c0 * v 1) * (c1 * v 0) := by ring
  rw [hv0, hw1, hv1, hw0] at hprod
  norm_num at hprod

private lemma volume_M_merid_zero : volume M_merid = 0 := by
  let K2 : Submodule ℝ E := LinearMap.ker (EuclideanSpace.proj (2 : Fin 3)).toLinearMap
  have hsub : M_merid ⊆ (K2 : Set E) := fun p hp => hp.2.2.2.2
  have hK2 : K2 ≠ ⊤ := by
    intro htop
    have hmem : EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈ K2 := by rw [htop]; trivial
    change (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 = 0 at hmem
    simp at hmem
  exact measure_mono_null hsub (Measure.addHaar_submodule volume K2 hK2)

private lemma volume_body_eq_integral (S : SmoothSupp) :
    (volume (body S)).toReal =
      ∫ p in Ω, p 0 ^ 2 * Real.sin (p 1) * S.val (sph (p 1) (p 2)) *
        det3 (sph (p 1) (p 2))
          (S.hess (sph (p 1) (p 2)) (eθ (p 1) (p 2)))
          (S.hess (sph (p 1) (p 2)) (eφ (p 2))) := by
  have himg_sub : Ψ S '' Ω ⊆ body S := by
    rintro _ ⟨p, hp, rfl⟩
    have h0 : (0 : E) ∈ body S := fun u hu => by rw [inner_zero_right]; exact (S.pos_on_sphere u hu).le
    have hg : S.grad (sph (p 1) (p 2)) ∈ body S := S.grad_mem_body (sph_norm _ _)
    have hconv := (body_convex S) h0 hg (a := 1 - p 0) (b := p 0) (by linarith [hp.2.1]) hp.1.le (by ring)
    simpa [Ψ] using hconv
  have hdiff_zero : volume (body S \ Ψ S '' Ω) = 0 := by
    let eN : E := WithLp.toLp 2 ![0, 0, 1]
    let eS : E := WithLp.toLp 2 ![0, 0, -1]
    let bad : Set E :=
      frontier (body S) ∪ {(0 : E)} ∪
        ((Submodule.span ℝ ({S.grad eN} : Set E) : Submodule ℝ E) : Set E) ∪
        ((Submodule.span ℝ ({S.grad eS} : Set E) : Submodule ℝ E) : Set E) ∪
        (Ψ S '' M_merid)
    have hsub_bad : body S \ Ψ S '' Ω ⊆ bad := by
      intro y ⟨hy_body, hy_nimg⟩
      by_cases hy_int : y ∈ interior (body S)
      · by_cases hy0 : y = 0
        · exact Or.inl (Or.inl (Or.inl (Or.inr hy0)))
        · obtain ⟨r, hr, u, hu, hy_eq⟩ := exists_radial_grad_of_mem_interior S hy_int hy0
          rcases unit_sphere_dichotomy hu with hN | hS | ⟨θ, hθ, hM⟩ | ⟨θ, hθ, φ, hφ, hO⟩
          · refine Or.inl (Or.inl (Or.inr ?_))
            rw [hy_eq, hN]
            exact Submodule.smul_mem _ r (Submodule.subset_span rfl)
          · refine Or.inl (Or.inr ?_)
            rw [hy_eq, hS]
            exact Submodule.smul_mem _ r (Submodule.subset_span rfl)
          · refine Or.inr ⟨WithLp.toLp 2 ![r, θ, 0], ?_, ?_⟩
            · exact ⟨hr.1, hr.2, hθ.1, hθ.2, rfl⟩
            · simp [Ψ, hy_eq, hM]
          · exfalso
            refine hy_nimg ⟨WithLp.toLp 2 ![r, θ, φ], ?_, ?_⟩
            · exact ⟨hr.1, hr.2, hθ.1, hθ.2, hφ.1, hφ.2⟩
            · simp [Ψ, hy_eq, hO]
      · refine Or.inl (Or.inl (Or.inl (Or.inl ?_)))
        exact ⟨subset_closure hy_body, hy_int⟩
    have hM_img_zero : volume (Ψ S '' M_merid) = 0 := by
      have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume M_merid_measurable
        (fun p _ => (Ψ_hasFDerivAt S p).hasFDerivWithinAt) (Ψ_injOn_M S) (fun _ => 1)
      simp only [mul_one, setLIntegral_one] at hcov
      rw [hcov]
      exact setLIntegral_measure_zero M_merid _ volume_M_merid_zero
    have hbad_zero : volume bad = 0 := by
      refine measure_mono_null (Set.Subset.rfl) ?_
      simp only [bad]
      refine measure_union_null (measure_union_null (measure_union_null (measure_union_null ?_ ?_) ?_) ?_) hM_img_zero
      · exact (body_convex S).addHaar_frontier (μ := volume)
      · exact measure_singleton 0
      · exact volume_span_singleton_zero _
      · exact volume_span_singleton_zero _
    exact measure_mono_null hsub_bad hbad_zero
  have hvol_eq : volume (body S) = volume (Ψ S '' Ω) := by
    have hsplit : body S = (Ψ S '' Ω) ∪ (body S \ Ψ S '' Ω) := (Set.union_sdiff_cancel himg_sub).symm
    apply le_antisymm
    · rw [hsplit]
      exact (measure_union_le _ _).trans (by rw [hdiff_zero, add_zero])
    · exact measure_mono himg_sub
  have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume Ω_measurable
    (fun p _ => (Ψ_hasFDerivAt S p).hasFDerivWithinAt) (Ψ_injOn_Ω S) (fun _ => 1)
  simp only [mul_one, setLIntegral_one] at hcov
  rw [hvol_eq, hcov]
  let J : E → ℝ := fun p => p 0 ^ 2 * Real.sin (p 1) * S.val (sph (p 1) (p 2)) *
    det3 (sph (p 1) (p 2))
      (S.hess (sph (p 1) (p 2)) (eθ (p 1) (p 2)))
      (S.hess (sph (p 1) (p 2)) (eφ (p 2)))
  have hJ_eq : ∀ p ∈ Ω, ENNReal.ofReal |(Ψ' S p).det| = ENNReal.ofReal (J p) := fun p hp => by
    rw [abs_of_pos (Ψ_det_pos_on_Ω S hp), Ψ_det_formula]
  rw [setLIntegral_congr_fun Ω_measurable hJ_eq]
  have hJ_cont : Continuous J := by
    have hp0 : Continuous (fun p : E => p 0) := (EuclideanSpace.proj 0).continuous
    have hp1 : Continuous (fun p : E => p 1) := (EuclideanSpace.proj 1).continuous
    have hp2 : Continuous (fun p : E => p 2) := (EuclideanSpace.proj 2).continuous
    have hsph_c : Continuous sphMap :=
      continuous_iff_continuousAt.mpr fun p => (sphMap_hasFDerivAt p).continuousAt
    have heθ_c : Continuous (fun p : E => eθ (p 1) (p 2)) := by
      have h0 : Continuous (fun p : E => Real.cos (p 1) * Real.cos (p 2)) :=
        (Real.continuous_cos.comp hp1).mul (Real.continuous_cos.comp hp2)
      have h1 : Continuous (fun p : E => Real.cos (p 1) * Real.sin (p 2)) :=
        (Real.continuous_cos.comp hp1).mul (Real.continuous_sin.comp hp2)
      have h2 : Continuous (fun p : E => -Real.sin (p 1)) := (Real.continuous_sin.comp hp1).neg
      have hpi : Continuous (fun p : E => WithLp.ofLp (eθ (p 1) (p 2))) := by
        rw [continuous_pi_iff]; intro i; fin_cases i
        · exact h0
        · exact h1
        · exact h2
      exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp hpi
    have heφ_c : Continuous (fun p : E => eφ (p 2)) := by
      have h0 : Continuous (fun p : E => -Real.sin (p 2)) := (Real.continuous_sin.comp hp2).neg
      have h1 : Continuous (fun p : E => Real.cos (p 2)) := Real.continuous_cos.comp hp2
      have hpi : Continuous (fun p : E => WithLp.ofLp (eφ (p 2))) := by
        rw [continuous_pi_iff]; intro i; fin_cases i
        · exact h0
        · exact h1
        · exact continuous_const
      exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp hpi
    have hval_c : Continuous (fun p : E => S.val (sph (p 1) (p 2))) :=
      S.val_continuousOn.comp_continuous hsph_c fun p => sph_ne_zero (p 1) (p 2)
    have hh1_c : Continuous (fun p : E => S.hess (sph (p 1) (p 2)) (eθ (p 1) (p 2))) :=
      S.hess_cont.comp_continuous (hsph_c.prodMk heθ_c) fun p => ⟨sph_ne_zero _ _, trivial⟩
    have hh2_c : Continuous (fun p : E => S.hess (sph (p 1) (p 2)) (eφ (p 2))) :=
      S.hess_cont.comp_continuous (hsph_c.prodMk heφ_c) fun p => ⟨sph_ne_zero _ _, trivial⟩
    have hdet_c : Continuous (fun p : E =>
        det3 (sph (p 1) (p 2)) (S.hess (sph (p 1) (p 2)) (eθ (p 1) (p 2)))
          (S.hess (sph (p 1) (p 2)) (eφ (p 2)))) := by
      have heq : (fun p : E => det3 (sph (p 1) (p 2)) (S.hess (sph (p 1) (p 2)) (eθ (p 1) (p 2)))
          (S.hess (sph (p 1) (p 2)) (eφ (p 2)))) = fun p =>
          (Matrix.of fun i (j : Fin 3) => match j with
            | 0 => sphMap p i
            | 1 => S.hess (sph (p 1) (p 2)) (eθ (p 1) (p 2)) i
            | 2 => S.hess (sph (p 1) (p 2)) (eφ (p 2)) i).det := rfl
      rw [heq]
      refine Continuous.matrix_det ?_
      change Continuous (fun p (i j : Fin 3) => match j with
        | 0 => sphMap p i
        | 1 => S.hess (sph (p 1) (p 2)) (eθ (p 1) (p 2)) i
        | 2 => S.hess (sph (p 1) (p 2)) (eφ (p 2)) i)
      rw [continuous_pi_iff]; intro i
      rw [continuous_pi_iff]; intro j
      fin_cases j
      · exact (EuclideanSpace.proj i).continuous.comp hsph_c
      · exact (EuclideanSpace.proj i).continuous.comp hh1_c
      · exact (EuclideanSpace.proj i).continuous.comp hh2_c
    exact (((hp0.pow 2).mul (Real.continuous_sin.comp hp1)).mul hval_c).mul hdet_c
  have hJ_int : IntegrableOn J Ω volume :=
    (hJ_cont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) 10)).mono_set Ω_subset_ball
  have hJ_nn : ∀ p ∈ Ω, 0 ≤ J p := fun p hp => by
    have := Ψ_det_pos_on_Ω S hp
    rw [Ψ_det_formula] at this
    exact this.le
  rw [← ofReal_integral_eq_lintegral_ofReal hJ_int
    ((ae_restrict_iff' Ω_measurable).mpr (Filter.Eventually.of_forall hJ_nn))]
  exact ENNReal.toReal_ofReal (setIntegral_nonneg Ω_measurable hJ_nn)

-- Module 4: Blend cubic polynomiality, Steiner-Blaschke identity, and proof of H1

private lemma mem_add_closedBall_of_inner_le {C : Set E} (hne : C.Nonempty) (hcpt : IsCompact C)
    (hconv : Convex ℝ C) {s : ℝ} (hs : 0 ≤ s) {y : E}
    (hy : ∀ u : E, ‖u‖ = 1 → inner ℝ u y ≤ supp C u + s) :
    y ∈ C + Metric.closedBall (0 : E) s := by
  have hcont : ContinuousOn (fun x : E => ‖y - x‖ ^ 2) C :=
    ((continuous_const.sub continuous_id).norm.pow 2).continuousOn
  obtain ⟨p, hp_mem, hp_min⟩ := hcpt.exists_isMinOn hne hcont
  by_cases hyp : y = p
  · exact ⟨p, hp_mem, 0, by simpa [Metric.mem_closedBall] using hs, by simp [hyp]⟩
  · have hpos : 0 < ‖y - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyp)
    let u : E := ‖y - p‖⁻¹ • (y - p)
    have hu : ‖u‖ = 1 := by
      simp only [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
      exact inv_mul_cancel₀ hpos.ne'
    have hproj : ∀ x ∈ C, inner ℝ (y - p) (x - p) ≤ 0 := by
      intro x hx
      by_contra hgt
      push Not at hgt
      have hxp_pos : 0 < ‖x - p‖ ^ 2 := by
        have hne_xp : x - p ≠ 0 := by intro h0; rw [h0, inner_zero_right] at hgt; linarith
        exact sq_pos_of_pos (norm_pos_iff.mpr hne_xp)
      let lam : ℝ := min 1 (inner ℝ (y - p) (x - p) / ‖x - p‖ ^ 2)
      have hlam_pos : 0 < lam := lt_min (by norm_num) (div_pos hgt hxp_pos)
      have hlam_le1 : lam ≤ 1 := min_le_left _ _
      have hlam_le : lam ≤ inner ℝ (y - p) (x - p) / ‖x - p‖ ^ 2 := min_le_right _ _
      have hmem : (1 - lam) • p + lam • x ∈ C :=
        hconv hp_mem hx (by linarith) hlam_pos.le (by ring)
      have hle : ‖y - p‖ ^ 2 ≤ ‖y - ((1 - lam) • p + lam • x)‖ ^ 2 := hp_min hmem
      have hsub : y - ((1 - lam) • p + lam • x) = (y - p) - lam • (x - p) := by module
      have hnorm_rhs : ‖(y - p) - lam • (x - p)‖ ^ 2 =
          ‖y - p‖ ^ 2 - 2 * lam * inner ℝ (y - p) (x - p) + lam ^ 2 * ‖x - p‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hlam_pos.le,
          mul_pow, real_inner_smul_right]
        ring
      rw [hsub, hnorm_rhs] at hle
      have hquad : lam * ‖x - p‖ ^ 2 ≤ inner ℝ (y - p) (x - p) :=
        (le_div_iff₀ hxp_pos).mp hlam_le
      nlinarith
    have hsupp_le : supp C u ≤ inner ℝ u p := by
      refine supp_le hne fun x hx => ?_
      have h1 := hproj x hx
      have h2 : inner ℝ u (x - p) ≤ 0 := by
        dsimp [u]; rw [real_inner_smul_left]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hpos.le) h1
      rw [inner_sub_right] at h2
      linarith
    have hnorm_le : ‖y - p‖ ≤ s := by
      have hdot : inner ℝ u (y - p) = ‖y - p‖ := by
        dsimp [u]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
        field_simp [hpos.ne']
      rw [← hdot, inner_sub_right]
      linarith [hy u hu, hsupp_le]
    exact ⟨p, hp_mem, y - p, by simpa [Metric.mem_closedBall, dist_zero_right] using hnorm_le,
      by abel⟩

private noncomputable def blend (S : SmoothSupp) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : SmoothSupp where
  val := fun x => (1 - t) * S.val x + t * S.val (-x)
  grad := fun x => (1 - t) • S.grad x - t • S.grad (-x)
  hess := fun x => (1 - t) • S.hess x + t • S.hess (-x)
  pos_hom := fun s hs x => by
    rw [← smul_neg, S.pos_hom s hs x, S.pos_hom s hs (-x)]; ring
  pos_on_sphere := fun u hu => by
    have h1 := S.pos_on_sphere u hu
    have h2 := S.pos_on_sphere (-u) (by rwa [norm_neg])
    by_cases ht : t = 0
    · subst ht; linarith
    · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
      nlinarith [mul_pos ht_pos h2, mul_nonneg (sub_nonneg.mpr ht1) h1.le]
  hasDeriv := fun x hx => by
    have hneg : HasFDerivAt (fun y : E => -y) (-ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id (𝕜 := ℝ) x).neg
    have h2 := (S.hasDeriv (-x) (neg_ne_zero.mpr hx)).comp x hneg
    have htot := ((S.hasDeriv x hx).const_mul (1 - t)).add (h2.const_mul t)
    refine htot.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, inner_sub_left, real_inner_smul_left,
      inner_neg_right, smul_eq_mul]
    ring
  grad_hasDeriv := fun x hx => by
    have hneg : HasFDerivAt (fun y : E => -y) (-ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id (𝕜 := ℝ) x).neg
    have h2 := (S.grad_hasDeriv (-x) (neg_ne_zero.mpr hx)).comp x hneg
    have htot := ((S.grad_hasDeriv x hx).const_smul (1 - t)).sub (h2.const_smul t)
    refine htot.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      neg_apply, ContinuousLinearMap.id_apply, map_neg, smul_neg, sub_neg_eq_add]
  hess_orth := fun u hu v => by
    simp only [add_apply, smul_apply, inner_add_right, real_inner_smul_right,
      S.hess_orth u hu v, mul_zero, zero_add]
    have h2 := S.hess_orth (-u) (by rwa [norm_neg]) v
    rw [inner_neg_left] at h2
    have h2' : inner ℝ u (S.hess (-u) v) = 0 := by linarith
    rw [h2', mul_zero]
  hess_symm := fun u hu v w huv huw => by
    simp only [add_apply, smul_apply, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right]
    have h1 := S.hess_symm u hu v w huv huw
    have h2 := S.hess_symm (-u) (by rwa [norm_neg]) v w
      (by rw [inner_neg_left, huv, neg_zero]) (by rw [inner_neg_left, huw, neg_zero])
    rw [h1, h2]
  hess_pos := fun u hu v hv huv => by
    simp only [add_apply, smul_apply, inner_add_left, real_inner_smul_left]
    have h1 := S.hess_pos u hu v hv huv
    have h2 := S.hess_pos (-u) (by rwa [norm_neg]) v hv (by rw [inner_neg_left, huv, neg_zero])
    by_cases ht : t = 0
    · subst ht; linarith
    · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
      nlinarith [mul_pos ht_pos h2, mul_nonneg (sub_nonneg.mpr ht1) h1.le]
  hess_cont := by
    let D : Set (E × E) := {x : E | x ≠ 0} ×ˢ Set.univ
    have hneg_map : Set.MapsTo (fun p : E × E => (-p.1, p.2)) D D := fun p hp =>
      ⟨neg_ne_zero.mpr hp.1, trivial⟩
    have h2 : ContinuousOn (fun p : E × E => S.hess (-p.1) p.2) D :=
      S.hess_cont.comp ((continuous_fst.neg.prodMk continuous_snd).continuousOn) hneg_map
    have htot := ((continuousOn_const (c := (1 - t : ℝ))).smul S.hess_cont).add
      ((continuousOn_const (c := t)).smul h2)
    refine htot.congr fun p _ => ?_
    simp

private lemma det3_blend_expand (u a₁ b₁ a₂ b₂ : E) (t : ℝ) :
    det3 u ((1 - t) • a₁ + t • b₁) ((1 - t) • a₂ + t • b₂) =
      (1 - t) ^ 2 * det3 u a₁ a₂ +
        (1 - t) * t * (det3 u a₁ b₂ + det3 u b₁ a₂) +
        t ^ 2 * det3 u b₁ b₂ := by
  simp only [det3, Matrix.det_fin_three, Matrix.of_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma volume_blend_cubic (S : SmoothSupp) :
    ∃ c₀ c₁ c₂ c₃ : ℝ, ∀ (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
      (volume (body (blend S ht0 ht1))).toReal =
        c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 := by
  let w : E → ℝ := fun p => p 0 ^ 2 * Real.sin (p 1)
  let v₁ : E → ℝ := fun p => S.val (sph (p 1) (p 2))
  let v₂ : E → ℝ := fun p => S.val (-sph (p 1) (p 2))
  let A₁ : E → E := fun p => S.hess (sph (p 1) (p 2)) (eθ (p 1) (p 2))
  let B₁ : E → E := fun p => S.hess (-sph (p 1) (p 2)) (eθ (p 1) (p 2))
  let A₂ : E → E := fun p => S.hess (sph (p 1) (p 2)) (eφ (p 2))
  let B₂ : E → E := fun p => S.hess (-sph (p 1) (p 2)) (eφ (p 2))
  let DAA : E → ℝ := fun p => det3 (sph (p 1) (p 2)) (A₁ p) (A₂ p)
  let DAB : E → ℝ := fun p => det3 (sph (p 1) (p 2)) (A₁ p) (B₂ p) + det3 (sph (p 1) (p 2)) (B₁ p) (A₂ p)
  let DBB : E → ℝ := fun p => det3 (sph (p 1) (p 2)) (B₁ p) (B₂ p)
  let f₀ : E → ℝ := fun p => w p * (v₁ p * DAA p)
  let f₁ : E → ℝ := fun p => w p * (-3 * v₁ p * DAA p + v₂ p * DAA p + v₁ p * DAB p)
  let f₂ : E → ℝ := fun p => w p * (3 * v₁ p * DAA p - 2 * v₂ p * DAA p - 2 * v₁ p * DAB p + v₂ p * DAB p + v₁ p * DBB p)
  let f₃ : E → ℝ := fun p => w p * (-v₁ p * DAA p + v₂ p * DAA p + v₁ p * DAB p - v₂ p * DAB p - v₁ p * DBB p + v₂ p * DBB p)
  have hcont_det : ∀ g₁ g₂ : E → E, Continuous g₁ → Continuous g₂ →
      Continuous (fun p : E => det3 (sph (p 1) (p 2)) (g₁ p) (g₂ p)) := by
    intro g₁ g₂ hg₁ hg₂
    have hsph_c : Continuous sphMap :=
      continuous_iff_continuousAt.mpr fun p => (sphMap_hasFDerivAt p).continuousAt
    unfold det3
    refine Continuous.matrix_det ?_
    change Continuous (fun p (i j : Fin 3) => match j with
      | 0 => sphMap p i
      | 1 => g₁ p i
      | 2 => g₂ p i)
    rw [continuous_pi_iff]; intro i
    rw [continuous_pi_iff]; intro j
    fin_cases j
    · exact (EuclideanSpace.proj i).continuous.comp hsph_c
    · exact (EuclideanSpace.proj i).continuous.comp hg₁
    · exact (EuclideanSpace.proj i).continuous.comp hg₂
  have hp0 : Continuous (fun p : E => p 0) := (EuclideanSpace.proj 0).continuous
  have hp1 : Continuous (fun p : E => p 1) := (EuclideanSpace.proj 1).continuous
  have hp2 : Continuous (fun p : E => p 2) := (EuclideanSpace.proj 2).continuous
  have hsph_c : Continuous sphMap :=
    continuous_iff_continuousAt.mpr fun p => (sphMap_hasFDerivAt p).continuousAt
  have heθ_c : Continuous (fun p : E => eθ (p 1) (p 2)) := by
    have hpi : Continuous (fun p : E => WithLp.ofLp (eθ (p 1) (p 2))) := by
      rw [continuous_pi_iff]; intro i; fin_cases i
      · exact (Real.continuous_cos.comp hp1).mul (Real.continuous_cos.comp hp2)
      · exact (Real.continuous_cos.comp hp1).mul (Real.continuous_sin.comp hp2)
      · exact (Real.continuous_sin.comp hp1).neg
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp hpi
  have heφ_c : Continuous (fun p : E => eφ (p 2)) := by
    have hpi : Continuous (fun p : E => WithLp.ofLp (eφ (p 2))) := by
      rw [continuous_pi_iff]; intro i; fin_cases i
      · exact (Real.continuous_sin.comp hp2).neg
      · exact Real.continuous_cos.comp hp2
      · exact continuous_const
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp hpi
  have hw_c : Continuous w := (hp0.pow 2).mul (Real.continuous_sin.comp hp1)
  have hv₁_c : Continuous v₁ := S.val_continuousOn.comp_continuous hsph_c fun p => sph_ne_zero _ _
  have hv₂_c : Continuous v₂ := S.val_continuousOn.comp_continuous hsph_c.neg fun p => neg_ne_zero.mpr (sph_ne_zero _ _)
  have hA₁_c : Continuous A₁ := S.hess_cont.comp_continuous (hsph_c.prodMk heθ_c) fun p => ⟨sph_ne_zero _ _, trivial⟩
  have hB₁_c : Continuous B₁ := S.hess_cont.comp_continuous (hsph_c.neg.prodMk heθ_c) fun p => ⟨neg_ne_zero.mpr (sph_ne_zero _ _), trivial⟩
  have hA₂_c : Continuous A₂ := S.hess_cont.comp_continuous (hsph_c.prodMk heφ_c) fun p => ⟨sph_ne_zero _ _, trivial⟩
  have hB₂_c : Continuous B₂ := S.hess_cont.comp_continuous (hsph_c.neg.prodMk heφ_c) fun p => ⟨neg_ne_zero.mpr (sph_ne_zero _ _), trivial⟩
  have hDAA_c : Continuous DAA := hcont_det A₁ A₂ hA₁_c hA₂_c
  have hDAB_c : Continuous DAB := (hcont_det A₁ B₂ hA₁_c hB₂_c).add (hcont_det B₁ A₂ hB₁_c hA₂_c)
  have hDBB_c : Continuous DBB := hcont_det B₁ B₂ hB₁_c hB₂_c
  have hint : ∀ f : E → ℝ, Continuous f → IntegrableOn f Ω volume := fun f hf =>
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) 10)).mono_set Ω_subset_ball
  have hf₀_int : IntegrableOn f₀ Ω volume := hint f₀ (hw_c.mul (hv₁_c.mul hDAA_c))
  have hf₁_int : IntegrableOn f₁ Ω volume := hint f₁ (by fun_prop)
  have hf₂_int : IntegrableOn f₂ Ω volume := hint f₂ (by fun_prop)
  have hf₃_int : IntegrableOn f₃ Ω volume := hint f₃ (by fun_prop)
  refine ⟨∫ p in Ω, f₀ p, ∫ p in Ω, f₁ p, ∫ p in Ω, f₂ p, ∫ p in Ω, f₃ p, fun t ht0 ht1 => ?_⟩
  rw [volume_body_eq_integral (blend S ht0 ht1)]
  have hpt : ∀ p : E,
      p 0 ^ 2 * Real.sin (p 1) * (blend S ht0 ht1).val (sph (p 1) (p 2)) *
          det3 (sph (p 1) (p 2))
            ((blend S ht0 ht1).hess (sph (p 1) (p 2)) (eθ (p 1) (p 2)))
            ((blend S ht0 ht1).hess (sph (p 1) (p 2)) (eφ (p 2))) =
        f₀ p + t * f₁ p + t ^ 2 * f₂ p + t ^ 3 * f₃ p := by
    intro p
    change w p * ((1 - t) * v₁ p + t * v₂ p) *
        det3 (sph (p 1) (p 2)) ((1 - t) • A₁ p + t • B₁ p) ((1 - t) • A₂ p + t • B₂ p) =
      f₀ p + t * f₁ p + t ^ 2 * f₂ p + t ^ 3 * f₃ p
    rw [det3_blend_expand]
    dsimp only [f₀, f₁, f₂, f₃, DAA, DAB, DBB]
    ring
  simp_rw [hpt]
  have hi1 : IntegrableOn (fun p => f₀ p + t * f₁ p) Ω volume :=
    hf₀_int.add (hf₁_int.const_mul t)
  have hi2 : IntegrableOn (fun p => (f₀ p + t * f₁ p) + t ^ 2 * f₂ p) Ω volume :=
    hi1.add (hf₂_int.const_mul (t ^ 2))
  rw [integral_add hi2 (hf₃_int.const_mul (t ^ 3)),
    integral_add hi1 (hf₂_int.const_mul (t ^ 2)),
    integral_add hf₀_int (hf₁_int.const_mul t),
    integral_const_mul, integral_const_mul, integral_const_mul]
  ring

private lemma volume_blend_symm (S : SmoothSupp) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (volume (body (blend S (sub_nonneg.mpr ht1) (sub_le_self 1 ht0)))).toReal =
      (volume (body (blend S ht0 ht1))).toReal := by
  have hset : body (blend S (sub_nonneg.mpr ht1) (sub_le_self 1 ht0)) =
      (fun x : E => -x) ⁻¹' body (blend S ht0 ht1) := by
    ext x
    simp only [body, Set.mem_ofPred_eq, Set.mem_preimage, blend]
    constructor
    · intro hx v hv
      have h := hx (-v) (by rwa [norm_neg])
      rw [inner_neg_left, neg_neg] at h
      rw [inner_neg_right]
      linarith
    · intro hx u hu
      have h := hx (-u) (by rwa [norm_neg])
      rw [inner_neg_left, inner_neg_right, neg_neg, neg_neg] at h
      linarith
  rw [hset]
  have hmp := (Measure.measurePreserving_neg (volume : Measure E)).measure_preimage_emb
    (Homeomorph.neg E).measurableEmbedding (body (blend S ht0 ht1))
  rw [hmp]

private lemma volume_closedBall_half :
    (volume (Metric.closedBall (0 : E) (1 / 2))).toReal = Real.pi / 6 := by
  rw [EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  ring

private lemma volume_body_add_ball_exact (S : SmoothSupp)
    (hwidth : ∀ u : E, ‖u‖ = 1 → S.val u + S.val (-u) = 1) {s : ℝ} (hs : 0 ≤ s) :
    (volume (body S + Metric.closedBall (0 : E) s)).toReal =
      (volume (body S)).toReal + (2 * (volume (body S)).toReal + 2 * Real.pi / 3) * s +
        2 * Real.pi * s ^ 2 + (4 * Real.pi / 3) * s ^ 3 := by
  obtain ⟨c₀, c₁, c₂, c₃, hpoly⟩ := volume_blend_cubic S
  have hsym0 := volume_blend_symm S (t := 0) le_rfl (by norm_num)
  have hsym4 := volume_blend_symm S (t := 1 / 4) (by norm_num) (by norm_num)
  have hp0 := hpoly 0 le_rfl (by norm_num)
  have hp1 := hpoly 1 (by norm_num) le_rfl
  have hp14 := hpoly (1 / 4) (by norm_num) (by norm_num)
  have hp34 := hpoly (3 / 4) (by norm_num) (by norm_num)
  have hp12 := hpoly (1 / 2) (by norm_num) (by norm_num)
  have heq01 : (volume (body (blend S (by norm_num : (0 : ℝ) ≤ 1) le_rfl))).toReal =
      (volume (body (blend S le_rfl (by norm_num : (0 : ℝ) ≤ 1)))).toReal := by
    have hset : body (blend S (by norm_num : (0 : ℝ) ≤ 1) le_rfl) =
        body (blend S (sub_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 1)) (sub_le_self 1 le_rfl)) := by
      ext x; simp [body, blend]
    rw [hset]; exact hsym0
  have heq34 : (volume (body (blend S (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) ≤ 1)))).toReal =
      (volume (body (blend S (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)))).toReal := by
    have hset : body (blend S (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) ≤ 1)) =
        body (blend S (sub_nonneg.mpr (by norm_num : (1 / 4 : ℝ) ≤ 1))
          (sub_le_self 1 (by norm_num : (0 : ℝ) ≤ 1 / 4))) := by
      ext x; simp only [body, blend, Set.mem_ofPred_eq]; norm_num
    rw [hset]; exact hsym4
  have hc3 : c₃ = 0 := by linarith
  have hc2 : c₂ = -c₁ := by linarith
  have hbody0 : body (blend S le_rfl (by norm_num : (0 : ℝ) ≤ 1)) = body S := by
    ext x; simp [body, blend]
  have hV0 : c₀ = (volume (body S)).toReal := by rw [hbody0] at hp0; linarith
  have hbody12 : body (blend S (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)) =
      Metric.closedBall (0 : E) (1 / 2) := by
    ext x
    simp only [body, blend, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
    constructor
    · intro hx
      by_cases hx0 : x = 0
      · subst hx0; norm_num
      · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        let u : E := ‖x‖⁻¹ • x
        have hu : ‖u‖ = 1 := by
          simp only [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
          exact inv_mul_cancel₀ hpos.ne'
        have hle := hx u hu
        have hdot : inner ℝ u x = ‖x‖ := by
          simp only [u, real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp [hpos.ne']
        linarith [hwidth u hu]
    · intro hx u hu
      have hcs : inner ℝ u x ≤ ‖x‖ := by
        have h := abs_real_inner_le_norm u x
        rw [hu, one_mul] at h
        exact le_trans (le_abs_self _) h
      linarith [hwidth u hu]
  have hV12 : c₀ + c₁ * (1 / 2) + c₂ * (1 / 2) ^ 2 + c₃ * (1 / 2) ^ 3 = Real.pi / 6 := by
    rw [← hp12, hbody12, volume_closedBall_half]
  have hc1 : c₁ = 4 * (Real.pi / 6 - (volume (body S)).toReal) := by linarith
  let t : ℝ := s / (1 + 2 * s)
  have hden : 0 < 1 + 2 * s := by linarith
  have ht0 : 0 ≤ t := div_nonneg hs hden.le
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
  have h1m2t : 1 - 2 * t = (1 + 2 * s)⁻¹ := by dsimp [t]; field_simp [hden.ne']; ring
  have h1m2t_pos : 0 < 1 - 2 * t := by rw [h1m2t]; exact inv_pos.mpr hden
  have hset : body (blend S ht0 ht1) = (1 - 2 * t) • (body S + Metric.closedBall (0 : E) s) := by
    ext y
    constructor
    · intro hy
      have hmem : (1 - 2 * t)⁻¹ • y ∈ body S + Metric.closedBall (0 : E) s := by
        refine mem_add_closedBall_of_inner_le (body_nonempty S) (body_compact S) (body_convex S) hs ?_
        intro u hu
        rw [supp_body S hu, real_inner_smul_right]
        have hle := hy u hu
        change inner ℝ u y ≤ (1 - t) * S.val u + t * S.val (-u) at hle
        have hval : (1 - t) * S.val u + t * S.val (-u) = (1 - 2 * t) * (S.val u + s) := by
          have hw := hwidth u hu
          have hts : (1 - 2 * t) * s = t := by rw [h1m2t]; dsimp [t]; field_simp [hden.ne']
          nlinarith
        rw [hval] at hle
        calc (1 - 2 * t)⁻¹ * inner ℝ u y ≤ (1 - 2 * t)⁻¹ * ((1 - 2 * t) * (S.val u + s)) :=
              mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr h1m2t_pos.le)
          _ = S.val u + s := by field_simp [h1m2t_pos.ne']
      exact ⟨(1 - 2 * t)⁻¹ • y, hmem, by dsimp only; rw [smul_smul, mul_inv_cancel₀ h1m2t_pos.ne', one_smul]⟩
    · rintro ⟨w, ⟨x, hx, z, hz, rfl⟩, rfl⟩ u hu
      change inner ℝ u ((1 - 2 * t) • (x + z)) ≤ (1 - t) * S.val u + t * S.val (-u)
      rw [real_inner_smul_right, inner_add_right]
      have hz_norm : ‖z‖ ≤ s := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hcs : inner ℝ u z ≤ s := by
        have h := abs_real_inner_le_norm u z
        rw [hu, one_mul] at h
        exact le_trans (le_abs_self _) (h.trans hz_norm)
      have hval : (1 - t) * S.val u + t * S.val (-u) = (1 - 2 * t) * (S.val u + s) := by
        have hw := hwidth u hu
        have hts : (1 - 2 * t) * s = t := by rw [h1m2t]; dsimp [t]; field_simp [hden.ne']
        nlinarith
      rw [hval]
      exact mul_le_mul_of_nonneg_left (by linarith [hx u hu, hcs]) h1m2t_pos.le
  have hvol_smul : (volume (body (blend S ht0 ht1))).toReal =
      (1 - 2 * t) ^ 3 * (volume (body S + Metric.closedBall (0 : E) s)).toReal := by
    have hfr : Module.finrank ℝ E = 3 := by simp
    rw [hset, Measure.addHaar_smul, hfr, abs_of_pos (pow_pos h1m2t_pos 3),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hpt := hpoly t ht0 ht1
  rw [hvol_smul, h1m2t, inv_pow] at hpt
  have hsol : (volume (body S + Metric.closedBall (0 : E) s)).toReal =
      (1 + 2 * s) ^ 3 * (c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3) := by
    have hmul := congrArg (fun x => (1 + 2 * s) ^ 3 * x) hpt
    have hcancel : (1 + 2 * s) ^ 3 * (((1 + 2 * s) ^ 3)⁻¹ *
        (volume (body S + Metric.closedBall (0 : E) s)).toReal) =
        (volume (body S + Metric.closedBall (0 : E) s)).toReal := by
      field_simp [hden.ne']
    linarith
  rw [hsol, hc3, hc2, hc1, hV0]
  dsimp [t]
  field_simp [hden.ne']
  ring

private lemma volume_add_ball_lower_bound {K : Set E} (hK : IsConstantWidthOne K)
    (hsub : K ⊆ Metric.closedBall (0 : E) R₀) {s : ℝ} (hs : 0 < s) :
    (volume K).toReal + (2 * (volume K).toReal + 2 * Real.pi / 3) * s +
        2 * Real.pi * s ^ 2 + (4 * Real.pi / 3) * s ^ 3 ≤
      (volume (K + Metric.closedBall (0 : E) s)).toReal := by
  have hKb_fin : volume (K + Metric.closedBall (0 : E) s) ≠ ⊤ := by
    have hsub' : K + Metric.closedBall (0 : E) s ⊆ Metric.closedBall (0 : E) (R₀ + s) := by
      rintro _ ⟨x, hx, z, hz, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hz ⊢
      have hxR : ‖x‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hsub hx
      exact (norm_add_le x z).trans (by linarith)
    exact ne_top_of_le_ne_top (isCompact_closedBall (0 : E) (R₀ + s)).measure_lt_top.ne (measure_mono hsub')
  let c : ℝ := min (1 / 100) (s / 16)
  have hc_pos : 0 < c := lt_min (by norm_num) (by linarith)
  let εn : ℕ → ℝ := fun n => c / ((n : ℝ) + 1)
  have hbound : ∀ n : ℕ,
      (1 - 20 * εn n) ^ 3 * (volume K).toReal +
        (2 * ((1 - 20 * εn n) ^ 3 * (volume K).toReal) + 2 * Real.pi / 3) * (s - 8 * εn n) +
        2 * Real.pi * (s - 8 * εn n) ^ 2 + (4 * Real.pi / 3) * (s - 8 * εn n) ^ 3 ≤
      (volume (K + Metric.closedBall (0 : E) s)).toReal := by
    intro n
    have hε : 0 < εn n := div_pos hc_pos (by positivity)
    have hε_le_c : εn n ≤ c := div_le_self hc_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hε_small : εn n ≤ 1 / 100 := hε_le_c.trans (min_le_left _ _)
    have h8ε_lt : 8 * εn n < s := by
      have : εn n ≤ s / 16 := hε_le_c.trans (min_le_right _ _)
      linarith
    let S := mkSmoothSupp hK hsub hε hε_small
    have ha_pos : 0 < 1 - 20 * εn n := by linarith
    have hK_sub_S : (1 - 20 * εn n) • K ⊆ body S := by
      rintro _ ⟨x, hx, rfl⟩ u hu
      rw [real_inner_smul_right]
      have hsupp_ge : 1 - R₀ ≤ supp K u := by
        have hw := supp_width hK u
        rw [hu] at hw
        have hneg := (abs_le.mp (supp_abs_le hK.1 hK.2.1 hsub (-u))).2
        rw [norm_neg, hu, mul_one] at hneg
        linarith
      have hclose := (abs_le.mp (Hval_close hK hsub hε hu)).1
      have hR0 : R₀ = 597 / 1000 := rfl
      have hle_supp : inner ℝ u x ≤ supp K u := inner_le_supp hK.2.1 hx
      change (1 - 20 * εn n) * inner ℝ u x ≤ Hval K (εn n) u
      nlinarith
    have hV_ge : (1 - 20 * εn n) ^ 3 * (volume K).toReal ≤ (volume (body S)).toReal := by
      have hfinS : volume (body S) ≠ ⊤ := (body_compact S).measure_lt_top (μ := volume) |>.ne
      have hmono := ENNReal.toReal_mono hfinS (measure_mono hK_sub_S)
      have hfr : Module.finrank ℝ E = 3 := by simp
      rw [Measure.addHaar_smul, hfr, abs_of_pos (pow_pos ha_pos 3),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hmono
      exact hmono
    have hS_sub_K : body S ⊆ K + Metric.closedBall (0 : E) (8 * εn n) := by
      intro y hy
      refine mem_add_closedBall_of_inner_le hK.1 hK.2.1 hK.2.2.1 (by linarith) fun u hu => ?_
      have hclose := (abs_le.mp (Hval_close hK hsub hε hu)).2
      have hyu : inner ℝ u y ≤ Hval K (εn n) u := hy u hu
      linarith
    have hball_sub : body S + Metric.closedBall (0 : E) (s - 8 * εn n) ⊆
        K + Metric.closedBall (0 : E) s := by
      rintro _ ⟨w, hw, z₂, hz₂, rfl⟩
      obtain ⟨x, hx, z₁, hz₁, rfl⟩ := hS_sub_K hw
      refine ⟨x, hx, z₁ + z₂, ?_, by dsimp only; abel⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hz₁ hz₂ ⊢
      exact (norm_add_le z₁ z₂).trans (by linarith)
    have hvol_le := ENNReal.toReal_mono hKb_fin (measure_mono hball_sub)
    have hexact := volume_body_add_ball_exact S (fun u hu => Hval_width hK hsub hε hu)
      (by linarith : 0 ≤ s - 8 * εn n)
    rw [hexact] at hvol_le
    nlinarith [hV_ge, h8ε_lt]
  have hε_tend : Filter.Tendsto εn Filter.atTop (nhds (0 : ℝ)) := by
    have h1 := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul c
    simpa [εn, div_eq_mul_inv] using h1
  have hlhs_tend : Filter.Tendsto (fun n : ℕ =>
      (1 - 20 * εn n) ^ 3 * (volume K).toReal +
        (2 * ((1 - 20 * εn n) ^ 3 * (volume K).toReal) + 2 * Real.pi / 3) * (s - 8 * εn n) +
        2 * Real.pi * (s - 8 * εn n) ^ 2 + (4 * Real.pi / 3) * (s - 8 * εn n) ^ 3)
      Filter.atTop (nhds ((volume K).toReal + (2 * (volume K).toReal + 2 * Real.pi / 3) * s +
        2 * Real.pi * s ^ 2 + (4 * Real.pi / 3) * s ^ 3)) := by
    have hpoly_c : Continuous (fun e : ℝ =>
        (1 - 20 * e) ^ 3 * (volume K).toReal +
          (2 * ((1 - 20 * e) ^ 3 * (volume K).toReal) + 2 * Real.pi / 3) * (s - 8 * e) +
          2 * Real.pi * (s - 8 * e) ^ 2 + (4 * Real.pi / 3) * (s - 8 * e) ^ 3) := by fun_prop
    have h0 := (hpoly_c.tendsto (0 : ℝ)).comp hε_tend
    simpa [Function.comp_def] using h0
  exact le_of_tendsto hlhs_tend (Filter.Eventually.of_forall hbound)

private theorem main_H1 : OMA.R_wp_in_meissner_body_R1_H2_R1.H1 := by
  intro K hK hsub
  change 2 * (volume K).toReal + 2 * Real.pi / 3 ≤ ∫ x in K, ψ ‖x‖
  let tn : ℕ → ℝ := fun n => 1 / (1000 * ((n : ℝ) + 1))
  have hstep : ∀ n : ℕ,
      (2 * (volume K).toReal + 2 * Real.pi / 3) * (1 - 20 * Real.sqrt (tn n)) ≤
        (∫ x in K, ψ ‖x‖) + 100 * tn n * (volume K).toReal := by
    intro n
    have ht_pos : 0 < tn n := by dsimp [tn]; positivity
    have ht_le : tn n ≤ 1 / 1000 := by
      dsimp [tn]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hsqrt_lt : 20 * Real.sqrt (tn n) < 1 := by
      have hsq : (20 * Real.sqrt (tn n)) ^ 2 < 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt ht_pos.le]; linarith
      nlinarith [Real.sqrt_nonneg (tn n)]
    let s : ℝ := tn n - 20 * tn n * Real.sqrt (tn n)
    have hs_pos : 0 < s := by
      have : s = tn n * (1 - 20 * Real.sqrt (tn n)) := by dsimp [s]; ring
      rw [this]; exact mul_pos ht_pos (by linarith)
    have hA := partA hK hsub ht_pos ht_le
    have hB := volume_add_ball_lower_bound hK hsub hs_pos
    have hpi_nn : 0 ≤ 2 * Real.pi * s ^ 2 + (4 * Real.pi / 3) * s ^ 3 := by positivity
    have hcomb : (2 * (volume K).toReal + 2 * Real.pi / 3) * s ≤
        tn n * (∫ x in K, ψ ‖x‖) + 100 * tn n ^ 2 * (volume K).toReal := by
      linarith
    have hdiv : tn n * ((2 * (volume K).toReal + 2 * Real.pi / 3) * (1 - 20 * Real.sqrt (tn n))) ≤
        tn n * ((∫ x in K, ψ ‖x‖) + 100 * tn n * (volume K).toReal) := by
      have h1 : tn n * ((2 * (volume K).toReal + 2 * Real.pi / 3) * (1 - 20 * Real.sqrt (tn n))) =
          (2 * (volume K).toReal + 2 * Real.pi / 3) * s := by dsimp [s]; ring
      have h2 : tn n * ((∫ x in K, ψ ‖x‖) + 100 * tn n * (volume K).toReal) =
          tn n * (∫ x in K, ψ ‖x‖) + 100 * tn n ^ 2 * (volume K).toReal := by ring
      linarith
    exact le_of_mul_le_mul_left hdiv ht_pos
  have ht_tend : Filter.Tendsto tn Filter.atTop (nhds (0 : ℝ)) := by
    have h1 := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 1000 : ℝ)
    have heq : (fun n : ℕ => (1 / 1000 : ℝ) * (1 / ((n : ℝ) + 1))) = tn := by
      funext n; dsimp [tn]; rw [one_div_mul_one_div]
    rw [heq] at h1
    simpa using h1
  have hlhs_tend : Filter.Tendsto
      (fun n : ℕ => (2 * (volume K).toReal + 2 * Real.pi / 3) * (1 - 20 * Real.sqrt (tn n)))
      Filter.atTop (nhds (2 * (volume K).toReal + 2 * Real.pi / 3)) := by
    have hc : Continuous (fun t : ℝ => (2 * (volume K).toReal + 2 * Real.pi / 3) * (1 - 20 * Real.sqrt t)) :=
      continuous_const.mul (continuous_const.sub (continuous_const.mul Real.continuous_sqrt))
    simpa [Function.comp_def] using (hc.tendsto (0 : ℝ)).comp ht_tend
  have hrhs_tend : Filter.Tendsto
      (fun n : ℕ => (∫ x in K, ψ ‖x‖) + 100 * tn n * (volume K).toReal)
      Filter.atTop (nhds (∫ x in K, ψ ‖x‖)) := by
    have hc : Continuous (fun t : ℝ => (∫ x in K, ψ ‖x‖) + 100 * t * (volume K).toReal) := by fun_prop
    simpa [Function.comp_def] using (hc.tendsto (0 : ℝ)).comp ht_tend
  exact le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (Filter.Eventually.of_forall hstep)

end OMA.Proof_wp_in_meissner_body_R1_H2_R1_H1

theorem OMA.solution : OMA.R_wp_in_meissner_body_R1_H2_R1.H1 :=
  OMA.Proof_wp_in_meissner_body_R1_H2_R1_H1.main_H1
