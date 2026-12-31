import OMAStatements.S_mo_258384_c2

open Set Filter RealInnerProductSpace
open scoped BigOperators Topology

theorem OMA.solution : type_of% @OMA.S_mo_258384_c2.main := by
  classical
  intro n K F α hn hc hv hf ha hm
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨a, haK⟩ := hn
  let r := ‖F a‖ / α + 1
  have hr : 0 < r := by dsimp [r]; positivity
  let C : Set E := K ∩ Metric.closedBall a r
  have haC : a ∈ C := ⟨haK, Metric.mem_closedBall_self hr.le⟩
  have hC : IsCompact C := IsCompact.of_isClosed_subset (isCompact_closedBall a r)
    (hc.inter Metric.isClosed_closedBall) inter_subset_right
  have hCv : Convex ℝ C := hv.inter (convex_closedBall a r)
  let g (y x : E) : ℝ := ⟪F y, x - y⟫
  have hg (y : E) : Continuous (g y) := continuous_const.inner (continuous_id.sub continuous_const)
  have finite (s : Finset C) : ∃ x ∈ C, ∀ y ∈ s, g y x ≤ 0 := by
    let f (x : E) := ∑ y ∈ s, (max 0 (g y x)) ^ 2
    have hfc : Continuous f := continuous_finset_sum _ fun y _ =>
      (continuous_const.max (hg y)).pow 2
    obtain ⟨p, hp, hmin⟩ := hC.exists_isMinOn ⟨a, haC⟩ hfc.continuousOn
    by_contra! h
    obtain ⟨y, hys, hy⟩ := h p hp
    let w (i : C) := max 0 (g i p)
    let W := ∑ i ∈ s, w i
    have hw (i : C) : 0 ≤ w i := le_max_left _ _
    have hyw : 0 < w y := lt_of_lt_of_le hy (le_max_right _ _)
    have hW : 0 < W := lt_of_lt_of_le hyw
      (Finset.single_le_sum (fun i _ => hw i) hys)
    let b (i : C) := w i / W
    have hb (i : C) : 0 ≤ b i := div_nonneg (hw i) hW.le
    have hb1 : ∑ i ∈ s, b i = 1 := by
      simp only [b, ← Finset.sum_div]
      exact div_self hW.ne'
    let q : E := ∑ i ∈ s, b i • (i : E)
    have hq : q ∈ C := hCv.sum_mem (fun i _ => hb i) hb1 (fun i _ => i.property)
    have hsum : ∑ i ∈ s, w i * ⟪F i, q - p⟫ < 0 := by
      have hlin : ∑ i ∈ s, w i * ⟪F q, q - (i : E)⟫ = 0 := by
        have H : ∑ i ∈ s, b i * ⟪F q, q - (i : E)⟫ = 0 := by
          simp only [inner_sub_right, mul_sub, Finset.sum_sub_distrib]
          rw [← Finset.sum_mul, hb1, one_mul]
          simp only [← real_inner_smul_right, ← inner_sum]
          change ⟪F q, q⟫ - ⟪F q, q⟫ = 0
          exact sub_self _
        have H' := congrArg (W * ·) H
        simp only [mul_zero, Finset.mul_sum, ← mul_assoc] at H'
        have hcancel (i : C) : W * (w i / W) = w i := by field_simp
        simpa only [b, hcancel] using H'
      have hmono : ∑ i ∈ s, w i * ⟪F i, q - (i : E)⟫ ≤ 0 := by
        rw [← hlin]
        apply Finset.sum_le_sum
        intro i hi
        apply mul_le_mul_of_nonneg_left _ (hw i)
        have H := hm (i : E) i.property.1 q hq.1
        have H0 : 0 ≤ α * ‖(i : E) - q‖ ^ 2 := by positivity
        rw [inner_sub_right, real_inner_comm (F i) ((i : E) - q),
          real_inner_comm (F q) ((i : E) - q)] at H
        rw [← neg_sub]
        simp only [inner_neg_right]
        linarith
      have hpos : 0 < ∑ i ∈ s, w i * g i p := by
        apply lt_of_lt_of_le (mul_pos hyw hy)
        exact Finset.single_le_sum (fun i _ => (by
          rcases le_or_gt (g i p) 0 with H | H
          · exact (show w i * g i p = 0 by simp [w, max_eq_left H]).ge
          · exact mul_nonneg (hw i) H.le)) hys
      have H (i : C) : ⟪F i, q - p⟫ = ⟪F i, q - (i : E)⟫ - g i p := by
        dsimp [g]
        simp only [inner_sub_right]
        ring
      simp only [H, mul_sub, Finset.sum_sub_distrib]
      linarith
    let L (t : ℝ) := ∑ i ∈ s, (g i (p + t • (q - p)) - min 0 (g i p)) ^ 2
    have hL (t : ℝ) : HasDerivAt L
        (∑ i ∈ s, 2 * (g i (p + t • (q - p)) - min 0 (g i p)) *
          ⟪F i, q - p⟫) t := by
      apply HasDerivAt.fun_sum
      intro i hi
      have H (u : ℝ) : g i (p + u • (q - p)) = g i p + u * ⟪F i, q - p⟫ := by
        dsimp [g]
        simp only [inner_sub_right, inner_add_right, real_inner_smul_right]
        ring
      simp only [H]
      simpa using
        (((hasDerivAt_const t (g i p)).add
          ((hasDerivAt_id t).mul_const ⟪F i, q - p⟫)).sub_const
            (min 0 (g i p))).fun_pow 2
    have hlocal : IsLocalMinOn L (Icc 0 1) 0 := by
      apply IsMinOn.localize
      intro t ht
      have hmem : p + t • (q - p) ∈ C := by
        convert hCv hp hq (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t) using 1
        rw [smul_sub, sub_smul, one_smul]
        abel
      have H (i : C) (x : E) :
          (max 0 (g i x)) ^ 2 ≤ (g i x - min 0 (g i p)) ^ 2 := by
        rcases le_or_gt (g i x) 0 with hneg | hpos
        · simp [max_eq_left hneg, sq_nonneg]
        · rw [max_eq_right hpos.le]
          nlinarith [mul_nonneg hpos.le (neg_nonneg.mpr (min_le_left 0 (g i p))),
            sq_nonneg (min 0 (g i p))]
      have H0 (i : C) : g i p - min 0 (g i p) = max 0 (g i p) := by
        rcases le_total 0 (g i p) with hh | hh
        · rw [min_eq_left hh, max_eq_right hh, sub_zero]
        · rw [min_eq_right hh, max_eq_left hh, sub_self]
      calc
        L 0 = f p := by simp [L, f, H0]
        _ ≤ f (p + t • (q - p)) := hmin hmem
        _ ≤ L t := Finset.sum_le_sum fun i _ => H i _
    have H0 (i : C) : g i p - min 0 (g i p) = w i := by
      dsimp [w]
      rcases le_total 0 (g i p) with hh | hh
      · rw [min_eq_left hh, max_eq_right hh, sub_zero]
      · rw [min_eq_right hh, max_eq_left hh, sub_self]
    have Hd := hL 0
    simp only [zero_smul, add_zero, H0, mul_assoc, ← Finset.mul_sum] at Hd
    have htan : (1 : ℝ) ∈ posTangentConeAt (Icc (0 : ℝ) 1) 0 := by
      have H : openSegment ℝ (0 : ℝ) 1 ⊆ Icc 0 1 := by
        rw [openSegment_eq_Ioo (by norm_num : (0 : ℝ) < 1)]
        exact Ioo_subset_Icc_self
      simpa using sub_mem_posTangentConeAt_of_openSegment_subset H
    have Hnon := hlocal.hasFDerivWithinAt_nonneg Hd.hasDerivWithinAt.hasFDerivWithinAt htan
    simp at Hnon
    linarith
  have hMint : ∃ p ∈ C, ∀ y ∈ C, g y p ≤ 0 := by
    by_contra! h
    let U (y : C) : Set E := {x | 0 < g y x}
    have hU (y : C) : IsOpen (U y) := isOpen_lt continuous_const (hg y)
    have hcover : C ⊆ ⋃ y, U y := fun p hp => by
      obtain ⟨y, hy, hv⟩ := h p hp
      exact mem_iUnion.mpr ⟨⟨y, hy⟩, hv⟩
    obtain ⟨s, hs⟩ := hC.elim_finite_subcover U hU hcover
    obtain ⟨p, hp, hps⟩ := finite s
    obtain ⟨y, hy⟩ := mem_iUnion.mp (hs hp)
    obtain ⟨hys, hy'⟩ := mem_iUnion.mp hy
    exact (not_lt_of_ge (hps y hys)) hy'
  obtain ⟨p, hp, hpm⟩ := hMint
  have vi (x : E) (hx : x ∈ C) : 0 ≤ ⟪F p, x - p⟫ := by
    let z (t : ℝ) := p + t • (x - p)
    have hz : Continuous z := continuous_const.add (continuous_id.smul continuous_const)
    have hzC {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : z t ∈ C := by
      convert hCv hp hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t) using 1
      dsimp [z]
      rw [smul_sub, sub_smul, one_smul]
      abel
    have hf' : ContinuousOn F C := hf.mono inter_subset_left
    have HH : ContinuousOn (fun t : ℝ => ⟪F (z t), x - p⟫) (Icc 0 1) :=
      (hf'.comp hz.continuousOn (fun _ ht => hzC ht)).inner continuousOn_const
    have H := HH 0 (by simp)
    have Hlim : Tendsto (fun t => ⟪F (z t), x - p⟫) (𝓝[>] (0 : ℝ))
        (𝓝 ⟪F p, x - p⟫) := by
      simpa [z] using H.mono_left (nhdsWithin_le_of_mem (mem_of_superset (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)) Ioc_subset_Icc_self))
    apply ge_of_tendsto Hlim
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have hh := hpm (z t) (hzC ⟨ht.1.le, ht.2⟩)
    have He : p - z t = -(t • (x - p)) := by dsimp [z]; abel
    dsimp [g] at hh
    rw [He, inner_neg_right, real_inner_smul_right] at hh
    exact nonneg_of_mul_nonneg_right (by linarith) ht.1
  have hdist : ‖p - a‖ < r := by
    have H := hm p hp.1 a haK
    have Hp := vi a haC
    rw [inner_sub_right, real_inner_comm (F p) (p - a),
      real_inner_comm (F a) (p - a)] at H
    have Hpa : p - a = -(a - p) := by abel
    rw [← neg_sub p a, inner_neg_right] at Hp
    have Hcs := real_inner_le_norm (F a) (a - p)
    rw [norm_sub_rev a p, ← neg_sub p a, inner_neg_right] at Hcs
    by_contra! hh
    have hlt : ‖F a‖ < α * ‖p - a‖ := by
      have Hdiv : ‖F a‖ / α < ‖p - a‖ := by dsimp [r] at hh; linarith
      simpa [mul_comm] using (div_lt_iff₀ ha).mp Hdiv
    nlinarith [mul_pos (lt_of_lt_of_le hr hh) (sub_pos.mpr hlt)]
  have hvp : ∀ x ∈ K, 0 ≤ ⟪F p, x - p⟫ := by
    intro x hx
    let t := min 1 ((r - ‖p - a‖) / (‖x - p‖ + 1))
    have ht : 0 < t := lt_min zero_lt_one (div_pos (sub_pos.mpr hdist) (by positivity))
    have ht1 : t ≤ 1 := min_le_left _ _
    have Ht : t * ‖x - p‖ ≤ r - ‖p - a‖ := by
      have H := (le_div_iff₀ (show 0 < ‖x - p‖ + 1 by positivity)).mp
        (min_le_right 1 ((r - ‖p - a‖) / (‖x - p‖ + 1)))
      linarith
    let z := p + t • (x - p)
    have hzK : z ∈ K := by
      convert hv hp.1 hx (sub_nonneg.mpr ht1) ht.le (sub_add_cancel 1 t) using 1
      dsimp [z]
      rw [smul_sub, sub_smul, one_smul]
      abel
    have hzC : z ∈ C := ⟨hzK, by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have H : z - a = (p - a) + t • (x - p) := by dsimp [z]; abel
      rw [H]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      linarith⟩
    have H := vi z hzC
    have He : z - p = t • (x - p) := by dsimp [z]; abel
    rw [He, real_inner_smul_right] at H
    exact nonneg_of_mul_nonneg_right H ht
  refine ⟨p, ⟨hp.1, hvp⟩, ?_⟩
  intro q hq
  have H := hm q hq.1 p hp.1
  have Hq := hq.2 p hp.1
  have Hp := hvp q hq.1
  rw [← neg_sub q p, inner_neg_right] at Hq
  rw [inner_sub_right, real_inner_comm (F q) (q - p),
    real_inner_comm (F p) (q - p)] at H
  by_contra hh
  have Hpos : 0 < α * ‖q - p‖ ^ 2 := by
    exact mul_pos ha (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hh)) _)
  linarith
