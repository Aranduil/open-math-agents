import OMAStatements.S_mo_362200_c2

open MeasureTheory Set Filter Topology ENNReal OMA.S_mo_362200_c2

private lemma mvt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (g g' : ℝ → F) (h : ℝ → ℝ) (T : ℝ)
    (hT : 0 ≤ T) (hg : ContinuousOn g (Icc 0 T))
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt g (g' t) (Ici t) t) (hh : Continuous h)
    (hb : ∀ t ∈ Ico 0 T, ‖g' t‖ ≤ h t) : ‖g T - g 0‖ ≤ ∫ t in (0:ℝ)..T, h t :=
  image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun t => g t - g 0) (f' := g')
    (B := fun s => ∫ u in (0:ℝ)..s, h u) (B' := h) (a := 0) (b := T)
    (hg.sub continuousOn_const) (fun t ht => (hd t ht).sub_const _) (by simp)
    (fun t => intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable _ _)
      (hh.stronglyMeasurableAtFilter _ _) hh.continuousAt) hb ⟨hT, le_rfl⟩

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma curve {w : E → ℝ} (hw : Continuous w) (hw0 : ∀ x, 0 < w x) {c : ℝ → E}
    (hc : ContDiffOn ℝ 1 c (Icc 0 1)) :
    ∃ H : ℝ → ℝ, Continuous H ∧ (∀ t, 0 ≤ H t) ∧
      (∀ t ∈ Icc (0:ℝ) 1, H t = w (c t) * ‖derivWithin c (Icc 0 1) t‖) ∧
      ∫ t in (0:ℝ)..1, w (c t) * ‖derivWithin c (Icc 0 1) t‖ = ∫ t in (0:ℝ)..1, H t := by
  have h1 : ContinuousOn (fun t => w (c t) * ‖derivWithin c (Icc 0 1) t‖) (Icc 0 1) :=
    (hw.comp_continuousOn hc.continuousOn).mul
      (hc.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).norm
  have key : ∀ t ∈ Icc (0:ℝ) 1, IccExtend (zero_le_one' ℝ)
      ((Icc (0:ℝ) 1).domRestrict (fun t => w (c t) * ‖derivWithin c (Icc 0 1) t‖)) t
      = w (c t) * ‖derivWithin c (Icc 0 1) t‖ := fun t ht => by rw [IccExtend_of_mem _ _ ht]; rfl
  exact ⟨_, (continuousOn_iff_continuous_domRestrict.1 h1).Icc_extend',
    fun _ => mul_nonneg (hw0 _).le (norm_nonneg _), key,
    intervalIntegral.integral_congr fun t ht => (key t (uIcc_of_le (zero_le_one' ℝ) ▸ ht)).symm⟩

private lemma cderiv {c : ℝ → E} (hc : ContDiffOn ℝ 1 c (Icc 0 1)) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    HasDerivWithinAt c (derivWithin c (Icc 0 1) t) (Ici t) t :=
  ((hc.differentiableOn one_ne_zero t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGE_of_mem ht)

private lemma lmem (v : E → ℝ) (r : ℝ) (x y : E) :
    (∫ t in (0 : ℝ)..1, v (x + t • (y - x)) ^ r * ‖y - x‖) ∈
    {l : ℝ | ∃ c : ℝ → E, ContDiffOn ℝ 1 c (Icc 0 1) ∧ c 0 = x ∧ c 1 = y ∧
    l = ∫ t in (0 : ℝ)..1, v (c t) ^ r * ‖derivWithin c (Icc 0 1) t‖} :=
  ⟨fun t => x + t • (y - x), ContDiff.contDiffOn (by fun_prop), by simp, by simp,
    intervalIntegral.integral_congr fun t ht => by
      have h : HasDerivAt (fun t : ℝ => x + t • (y - x)) (y - x) t := by
        simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
      simp only; rw [h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t (uIcc_of_le (zero_le_one' ℝ) ▸ ht))]⟩

private lemma rlo {v : E → ℝ} {r : ℝ} (hw : Continuous fun x => v x ^ r) (hw0 : ∀ x, 0 < v x ^ r)
    (x y : E) (R m : ℝ) (_hR : 0 < R) (hm : 0 ≤ m) (hb : ∀ z, ‖z - x‖ < R → m ≤ v z ^ r) :
    m * min ‖y - x‖ R ≤ rho v r x y := by
  refine le_csInf ⟨_, lmem v r x y⟩ ?_
  rintro l ⟨c, hc, h0, h1, rfl⟩
  obtain ⟨H, hH, hH0, hHe, hHi⟩ := curve hw hw0 hc
  rw [hHi]
  have hT : ∃ T ∈ Icc (0:ℝ) 1, (∀ t ∈ Ico 0 T, ‖c t - x‖ < R) ∧ min ‖y - x‖ R ≤ ‖c T - x‖ := by
    by_cases hex : ∃ t ∈ Icc (0:ℝ) 1, R ≤ ‖c t - x‖
    · have hcp : IsCompact (Icc (0:ℝ) 1 ∩ {t | R ≤ ‖c t - x‖}) :=
        isCompact_Icc.of_isClosed_subset
          (((hc.continuousOn.sub continuousOn_const).norm).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
          inter_subset_left
      obtain ⟨T, hTm, hTl⟩ := hcp.exists_isLeast (by obtain ⟨t, h, h'⟩ := hex; exact ⟨t, h, h'⟩)
      exact ⟨T, hTm.1, fun t ht => by_contra fun hc' =>
        absurd ht.2 (not_lt.2 (hTl ⟨⟨ht.1, ht.2.le.trans hTm.1.2⟩, not_lt.1 hc'⟩)),
        (min_le_right _ _).trans hTm.2⟩
    · push Not at hex
      exact ⟨1, ⟨zero_le_one, le_rfl⟩, fun t ht => hex t ⟨ht.1, ht.2.le⟩, h1 ▸ min_le_left _ _⟩
  obtain ⟨T, hT, hin, hout⟩ := hT
  have h2 := mvt (fun t => m • c t) (fun t => m • derivWithin c (Icc 0 1) t) H T hT.1
    ((hc.continuousOn.mono (Icc_subset_Icc_right hT.2)).const_smul m)
    (fun t ht => (cderiv hc ⟨ht.1, ht.2.trans_le hT.2⟩).const_smul m) hH
    (fun t ht => by
      rw [norm_smul, Real.norm_of_nonneg hm, hHe t ⟨ht.1, ht.2.le.trans hT.2⟩]
      exact mul_le_mul_of_nonneg_right (hb _ (hin t ht)) (norm_nonneg _))
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hm, h0] at h2
  exact (mul_le_mul_of_nonneg_left hout hm).trans <| h2.trans <|
    intervalIntegral.integral_mono_interval le_rfl hT.1 hT.2 (ae_of_all _ hH0) (hH.intervalIntegrable _ _)

private lemma rrat {v : E → ℝ} {r : ℝ} (hw : Continuous fun x => v x ^ r)
    (hw0 : ∀ x, 0 < v x ^ r) (x : E) :
    Tendsto (fun y => rho v r x y / ‖x - y‖) (𝓝[≠] x) (𝓝 (v x ^ r)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  set η' := min (η / 2) (v x ^ r)
  obtain ⟨R, hR, hball⟩ := Metric.continuous_iff.1 hw x η' (lt_min (by linarith) (hw0 x))
  refine ⟨R, hR, fun {y} hy hd => ?_⟩
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hy))
  have hd' : ‖y - x‖ < R := by rwa [dist_eq_norm] at hd
  have hz : ∀ z, ‖z - x‖ < R → |v z ^ r - v x ^ r| < η' := fun z hz => by
    have := hball z (by rwa [dist_eq_norm]); rwa [Real.dist_eq] at this
  have hlo := rlo hw hw0 x y R (v x ^ r - η') hR (sub_nonneg.2 (min_le_right _ _))
    (fun z h => by have := (abs_lt.1 (hz z h)).1; linarith)
  have hup : rho v r x y ≤ (v x ^ r + η') * ‖y - x‖ := by
    refine (csInf_le ⟨0, ?_⟩ (lmem v r x y)).trans ?_
    · rintro l ⟨c, -, -, -, rfl⟩
      exact intervalIntegral.integral_nonneg zero_le_one fun _ _ => mul_nonneg (hw0 _).le (norm_nonneg _)
    · have hcont : Continuous fun t : ℝ => v (x + t • (y - x)) ^ r * ‖y - x‖ :=
        (hw.comp (by fun_prop : Continuous fun t : ℝ => x + t • (y - x))).mul continuous_const
      calc _ ≤ ∫ _ in (0:ℝ)..1, (v x ^ r + η') * ‖y - x‖ := by
            refine intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable _ _)
              (continuous_const.intervalIntegrable _ _) fun t ht =>
              mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            have := (abs_lt.1 (hz (x + t • (y - x)) <| by
              rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
              exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hd')).2; linarith
        _ = _ := by simp
  rw [min_eq_left hd'.le, norm_sub_rev] at hlo; rw [norm_sub_rev] at hup
  have h1 := (le_div_iff₀ hpos).2 hlo; have h2 := (div_le_iff₀ hpos).2 hup
  have h3 : η' ≤ η / 2 := min_le_left _ _
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

private lemma stend (q : E → ℝ) (x : E) (L : ℝ)
    (h1 : ∀ a, L < a → ∀ᶠ y in 𝓝[≠] x, q y ≤ a)
    (h2 : ∀ a, 0 ≤ a → a < L → ∃ᶠ y in 𝓝[≠] x, a ≤ q y) :
    Tendsto (fun ε : ℝ => ⨆ (y : E) (_ : 0 < ‖x - y‖ ∧ ‖x - y‖ < ε), ENNReal.ofReal (q y))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal L)) := by
  rw [tendsto_order]; constructor
  · intro b hb
    have hbt : b ≠ ∞ := (hb.trans_le le_top).ne
    obtain ⟨a, ha1, ha2⟩ := exists_between ((ENNReal.lt_ofReal_iff_toReal_lt hbt).1 hb)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hev : ∀ᶠ y in 𝓝[≠] x, 0 < ‖x - y‖ ∧ ‖x - y‖ < ε := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hε)]
        with y hy hy'
      exact ⟨norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hy)), by rwa [Metric.mem_ball, dist_comm, dist_eq_norm] at hy'⟩
    obtain ⟨y, hy, hy'⟩ := ((h2 a (ENNReal.toReal_nonneg.trans ha1.le) ha2).and_eventually hev).exists
    exact lt_of_lt_of_le ((ENNReal.lt_ofReal_iff_toReal_lt hbt).2 (ha1.trans_le hy))
      (le_iSup₂ (f := fun (y : E) (_ : 0 < ‖x - y‖ ∧ ‖x - y‖ < ε) => ENNReal.ofReal (q y)) y hy')
  · intro b hb
    obtain ⟨b', hb1, hb2⟩ := exists_between hb
    have hbt : b' ≠ ∞ := (hb2.trans_le le_top).ne
    have hLb : L < b'.toReal := by_contra fun hc =>
      absurd hb1 (not_lt.2 (by rw [← ENNReal.ofReal_toReal hbt]; exact ENNReal.ofReal_le_ofReal (not_lt.1 hc)))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (h1 _ hLb))
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    refine lt_of_le_of_lt (iSup₂_le fun y hy => ENNReal.ofReal_le_of_le_toReal (hball (y := y) ?_ ?_)) hb2
    · rw [dist_comm, dist_eq_norm]; exact hy.2.trans hε.2
    · rintro rfl; simp at hy
end

theorem OMA.solution : type_of% @OMA.S_mo_362200_c2.main := by
  intro E _ _ _ _ _ v r μ _ f hv hv0 hinf hr _ _ _ hf
  have hw : Continuous fun x => v x ^ r := hv.rpow_const fun x => .inl (hv0 x).ne'
  have ha : 0 < (⨅ x, v x) ^ r := Real.rpow_pos_of_pos hinf r
  have hw0 : ∀ x, (⨅ x, v x) ^ r ≤ v x ^ r := fun x =>
    Real.rpow_le_rpow hinf.le (ciInf_le ⟨0, by rintro _ ⟨z, rfl⟩; exact (hv0 z).le⟩ x) hr.le
  have hwp : ∀ x, 0 < v x ^ r := fun x => ha.trans_le (hw0 x)
  have rpos : ∀ x y, x ≠ y → 0 < rho v r x y := fun x y hxy => by
    have hpos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hxy))
    have := rlo hw hwp x y ‖y - x‖ _ hpos ha.le fun z _ => hw0 z
    rw [min_self] at this; exact (mul_pos ha hpos).trans_le this
  have h4 : ∀ x, Tendsto (fun ε : ℝ => ⨆ (y : E) (_ : 0 < ‖x - y‖ ∧ ‖x - y‖ < ε),
      ENNReal.ofReal (|f x - f y| / rho v r x y)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (‖fderiv ℝ f x‖ / v x ^ r))) := by
    intro x
    have hrat := rrat hw hwp x
    refine stend _ x _ (fun b hb => ?_) (fun b hb0 hb => ?_)
    · have hb' : ‖fderiv ℝ f x‖ < b * v x ^ r := (div_lt_iff₀ (hwp x)).1 hb
      obtain ⟨K, hK1, hK2⟩ := exists_between hb'
      filter_upwards [(hrat.const_mul b).eventually (lt_mem_nhds hK2),
        mem_nhdsWithin_of_mem_nhds ((hf x).hasFDerivAt.isLittleO.def (sub_pos.2 hK1)),
        self_mem_nhdsWithin] with y h1 h2 hy
      have hxy : x ≠ y := Ne.symm hy
      have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
      rw [div_le_iff₀ (rpos x y hxy)]
      have h3 : K * ‖x - y‖ < b * rho v r x y := by rwa [← mul_div_assoc, lt_div_iff₀ hpos] at h1
      have h4 := (fderiv ℝ f x).le_opNorm (y - x)
      have h5 : |f x - f y| ≤ K * ‖y - x‖ := by
        rw [abs_sub_comm, ← Real.norm_eq_abs]
        have := norm_add_le (f y - f x - fderiv ℝ f x (y - x)) (fderiv ℝ f x (y - x))
        rw [sub_add_cancel] at this; linarith
      rw [norm_sub_rev] at h5; linarith
    · have hb' : b * v x ^ r < ‖fderiv ℝ f x‖ := (lt_div_iff₀ (hwp x)).1 hb
      have hbw : 0 ≤ b * v x ^ r := mul_nonneg hb0 (hwp x).le
      obtain ⟨K, hK1, hK2⟩ := exists_between hb'
      obtain ⟨K', hK3, hK4⟩ := exists_between hK2
      obtain ⟨u, hu1, hu2⟩ := (fderiv ℝ f x).exists_lt_apply_of_lt_opNorm hK4
      have hK' : 0 < K' := by linarith
      have hu0 : 0 < ‖u‖ := norm_pos_iff.2 fun h => by simp [h] at hu2; linarith
      have hline : Tendsto (fun t : ℝ => x + t • u) (𝓝[>] 0) (𝓝[≠] x) :=
        tendsto_nhdsWithin_iff.2 ⟨by
          have h := (show Continuous fun t : ℝ => x + t • u by fun_prop).tendsto 0
          simp only [zero_smul, add_zero] at h; exact h.mono_left nhdsWithin_le_nhds,
          by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
             simp only [mem_compl_iff, mem_singleton_iff, add_eq_left, smul_eq_zero, not_or]
             exact ⟨ht.ne', norm_pos_iff.1 hu0⟩⟩
      refine hline.frequently (Eventually.frequently ?_)
      filter_upwards [hline.eventually ((hrat.const_mul b).eventually (gt_mem_nhds hK1)),
        hline.eventually (mem_nhdsWithin_of_mem_nhds ((hf x).hasFDerivAt.isLittleO.def (sub_pos.2 hK3))),
        hline.eventually self_mem_nhdsWithin, self_mem_nhdsWithin] with t h1 h2 hy (ht : 0 < t)
      set y := x + t • u with hydef
      have hxy : x ≠ y := Ne.symm hy
      have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
      rw [le_div_iff₀ (rpos x y hxy)]
      have h3 : b * rho v r x y < K * ‖x - y‖ := by rwa [← mul_div_assoc, div_lt_iff₀ hpos] at h1
      have hyx : y - x = t • u := by simp [hydef]
      have h6 : ‖y - x‖ = t * ‖u‖ := by rw [hyx, norm_smul, Real.norm_of_nonneg ht.le]
      have h4 : K' * ‖y - x‖ ≤ ‖fderiv ℝ f x (y - x)‖ := by
        rw [h6, hyx, map_smul, norm_smul, Real.norm_of_nonneg ht.le]
        have : K' * ‖u‖ ≤ K' := mul_le_of_le_one_right hK'.le hu1.le; nlinarith
      have h5 := norm_sub_norm_le (fderiv ℝ f x (y - x)) (f y - f x)
      rw [norm_sub_rev (fderiv ℝ f x (y - x)), Real.norm_eq_abs (f y - f x), abs_sub_comm] at h5
      rw [norm_sub_rev] at h3; linarith
  refine ⟨?_, h4, fun _ x => ?_⟩
  · rw [lipNorm, add_comm]; congr 1
    refine le_antisymm ?_ (iSup_le fun x => le_of_tendsto (h4 x) (Eventually.of_forall fun _ =>
      iSup₂_le fun y hy => le_iSup_of_le x (le_iSup₂_of_le y (sub_ne_zero.1 (norm_pos_iff.1 hy.1)) le_rfl)))
    by_cases hS : (⨆ x : E, ENNReal.ofReal (‖fderiv ℝ f x‖ / v x ^ r)) = ∞
    · rw [hS]; exact le_top
    set s := (⨆ x : E, ENNReal.ofReal (‖fderiv ℝ f x‖ / v x ^ r)).toReal with hs
    have hD : ∀ z, ‖fderiv ℝ f z‖ ≤ s * v z ^ r := fun z => (div_le_iff₀ (hwp z)).1 <|
      (ENNReal.ofReal_le_iff_le_toReal hS).1 (le_iSup (fun x : E => ENNReal.ofReal (‖fderiv ℝ f x‖ / v x ^ r)) z)
    refine iSup_le fun x => iSup₂_le fun y hxy => ?_
    rw [ENNReal.ofReal_le_iff_le_toReal hS, ← hs, div_le_iff₀ (rpos x y hxy)]
    have hm : ∀ l ∈ {l : ℝ | ∃ c : ℝ → E, ContDiffOn ℝ 1 c (Icc 0 1) ∧ c 0 = x ∧ c 1 = y ∧
        l = ∫ t in (0 : ℝ)..1, v (c t) ^ r * ‖derivWithin c (Icc 0 1) t‖}, |f x - f y| ≤ s * l := by
      rintro l ⟨c, hc, h0, h1, rfl⟩
      obtain ⟨H, hH, -, hHe, hHi⟩ := curve hw hwp hc
      rw [hHi, ← intervalIntegral.integral_const_mul]
      have := mvt (fun t => f (c t)) (fun t => fderiv ℝ f (c t) (derivWithin c (Icc 0 1) t))
        (fun t => s * H t) 1 zero_le_one (hf.continuous.comp_continuousOn hc.continuousOn)
        (fun t ht => (hf (c t)).hasFDerivAt.comp_hasDerivWithinAt t (cderiv hc ht))
        (hH.const_mul s) (fun t ht => by
          rw [hHe t ⟨ht.1, ht.2.le⟩, ← mul_assoc]
          exact ((fderiv ℝ f (c t)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hD _) (norm_nonneg _)))
      simp only [h0, h1] at this; rwa [Real.norm_eq_abs, abs_sub_comm] at this
    have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
    rcases hs0.eq_or_lt with h | h
    · have := hm _ (lmem v r x y); rw [← h] at this ⊢; simpa using this
    · exact (div_le_iff₀' h).1 (le_csInf ⟨_, lmem v r x y⟩ fun l hl => (div_le_iff₀' h).2 (hm l hl))
  · have hrat := rrat hw hwp x
    have : (𝓝[≠] x).NeBot := Module.punctured_nhds_neBot ℝ E x
    exact stend _ x _ (fun a h => (hrat.eventually (gt_mem_nhds h)).mono fun _ h => h.le)
      (fun a _ h => ((hrat.eventually (lt_mem_nhds h)).mono fun _ h => h.le).frequently)
