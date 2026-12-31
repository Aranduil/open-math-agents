import OMAStatements.S_mo_184588_c2

open Filter Topology Set OMA.S_mo_184588_c2

theorem OMA.solution : type_of% @OMA.S_mo_184588_c2.main := by
  intro K hc hK h0
  let E := EuclideanSpace ℝ (Fin 2)
  have hK0 : K ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.1 h0
  have gp : ∀ x : E, x ≠ 0 → 0 < gauge K x := fun x hx =>
    (gauge_pos (absorbent_nhds_zero hK0) ((NormedSpace.isVonNBounded_iff ℝ).2 hK.isBounded)).2 hx
  have hfr : ∀ y : E, y ≠ 0 → (gauge K y)⁻¹ • y ∈ frontier K := fun y hy => by
    rw [← gauge_eq_one_iff_mem_frontier hc hK0, gauge_smul_of_nonneg (inv_nonneg.2 (gp y hy).le),
      smul_eq_mul]; exact inv_mul_cancel₀ (gp y hy).ne'
  refine ⟨fun h => ?_, fun n hn => ?_⟩
  · obtain ⟨x, hx⟩ := exists_ne (0 : E)
    have key : ∀ y : E, fderiv ℝ (gauge K) 0 y = gauge K y := fun y => by
      have h1 : HasFDerivAt (gauge K) (fderiv ℝ (gauge K) 0) ((0 : ℝ) • y) := by
        rw [zero_smul]; exact h.hasFDerivAt
      have h3 := (h1.comp_hasDerivAt (0 : ℝ)
        (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const y)).hasDerivWithinAt (s := Ici 0)
      have h4 : HasDerivWithinAt (fun s : ℝ => s * gauge K y) (gauge K y) (Ici 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (gauge K y)).hasDerivWithinAt (s := Ici 0)
      exact (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ h3
        (h4.congr (fun s hs => by simp [gauge_smul_of_nonneg (mem_Ici.1 hs)]) (by simp))
    have h1 := gp x hx; have h2 := gp (-x) (neg_ne_zero.2 hx)
    rw [← key] at h1 h2; rw [map_neg] at h2; linarith
  · have hn' : (1 : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by exact_mod_cast hn
    have hn0 : (n : WithTop ℕ∞) ≠ 0 := by rintro h; rw [h] at hn'; simp at hn'
    constructor
    · intro H x hx
      have hx0 : x ≠ 0 := hx
      obtain ⟨U, hU, hpU, f, hf, hf', hz⟩ := H _ (hfr x hx0)
      set r := gauge K x; have hrpos : 0 < r := gp x hx0
      set p := r⁻¹ • x with hp
      have hfa : ContDiffAt ℝ n f p := hf.contDiffAt (hU.mem_nhds hpU)
      have hfd : HasFDerivAt f (fderiv ℝ f p) p := (hfa.differentiableAt hn0).hasFDerivAt
      have hzero : ∀ y ∈ frontier K, y ∈ U → f y = 0 := fun y h1 h2 =>
        ((Set.ext_iff.1 hz y).1 ⟨h1, h2⟩).2
      have hfp : f p = 0 := hzero p (hfr x hx0) hpU
      have htr : fderiv ℝ f p p ≠ 0 := by
        intro hpp
        have ev_pos : ∀ {g : E → ℝ} {g' : E →L[ℝ] ℝ} {w : E}, HasFDerivAt g g' p → g p = 0 →
            0 < g' w → ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < g (p + s • w) := by
          intro g g' w hg hgp hw
          have h2 : HasDerivAt (fun s : ℝ => g (p + s • w)) (g' w) 0 :=
            (show HasFDerivAt g g' (p + (0 : ℝ) • w) by simpa using hg).comp_hasDerivAt (0 : ℝ)
              (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p)
          have h3 := (hasDerivAt_iff_tendsto_slope.1 h2).eventually (lt_mem_nhds hw)
          filter_upwards [nhdsWithin_mono _ (fun _ hx => ne_of_gt hx) h3, self_mem_nhdsWithin] with s hs hs0
          have hs0' : (0 : ℝ) < s := hs0
          simp only [slope_def_field, zero_smul, add_zero, hgp, sub_zero] at hs
          exact (div_pos_iff_of_pos_right hs0').1 hs
        obtain ⟨w, hw1, hw2, hw⟩ : ∃ w, w ∈ interior K ∧ -w ∈ interior K ∧ 0 < fderiv ℝ f p w := by
          obtain ⟨v, hv⟩ : ∃ v, 0 < fderiv ℝ f p v := by
            by_contra hcon; push Not at hcon; apply hf'; ext v
            have h1 := hcon v; have h2 := hcon (-v); simp only [map_neg] at h2
            simp only [zero_apply]; linarith
          have t1 : Tendsto (fun s : ℝ => s • v) (𝓝[>] 0) (𝓝 0) := by
            simpa using ((show Continuous (fun s : ℝ => s • v) by fun_prop).tendsto 0).mono_left nhdsWithin_le_nhds
          have t2 : Tendsto (fun s : ℝ => -(s • v)) (𝓝[>] 0) (𝓝 0) := by simpa using t1.neg
          have hnI := isOpen_interior.mem_nhds h0
          obtain ⟨s, ⟨hs1, hs2⟩, hs3⟩ :=
            ((t1.eventually hnI).and (t2.eventually hnI)).and self_mem_nhdsWithin |>.exists
          exact ⟨s • v, hs1, hs2, by simpa using mul_pos (show (0 : ℝ) < s from hs3) hv⟩
        obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hU p hpU
        have near : ∀ u : E, ∀ᶠ s : ℝ in 𝓝[>] 0, p + s • u ∈ Metric.ball p ρ := fun u => by
          have t := ((show Continuous (fun s : ℝ => p + s • u) by fun_prop).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
          simp only [zero_smul, add_zero] at t; exact t.eventually (Metric.ball_mem_nhds p hρ)
        have hlt : ∀ᶠ s : ℝ in 𝓝[>] 0, s < 1 := nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
        obtain ⟨s, h1, h2, h3, h4, h5, h6⟩ :=
          ((ev_pos (w := w - p) hfd hfp (by simpa [hpp] using hw)).and
            ((ev_pos (g := fun y => -f y) (w := -w - p) hfd.neg (by simp [hfp]) (by simpa [hpp] using hw)).and
              ((near (w - p)).and ((near (-w - p)).and (hlt.and self_mem_nhdsWithin))))).exists
        have h6' : (0 : ℝ) < s := h6
        have int : ∀ u ∈ interior K, p + s • (u - p) ∈ interior K := fun u hu => by
          have := hc.combo_self_interior_mem_interior (hK.isClosed.frontier_subset (hfr x hx0)) hu
            (a := 1 - s) (b := s) (by linarith) h6' (by ring)
          convert this using 1; module
        have hseg : segment ℝ (p + s • (w - p)) (p + s • (-w - p)) ⊆ Metric.ball p ρ :=
          (convex_ball p ρ).segment_subset h3 h4
        obtain ⟨z, hz1, hz2⟩ := (convex_segment (𝕜 := ℝ) (p + s • (w - p)) (p + s • (-w - p))).isPreconnected.intermediate_value
          (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _) (hf.continuousOn.mono (hseg.trans hball))
          (show (0 : ℝ) ∈ Icc _ _ from ⟨by linarith, h1.le⟩)
        exact (((Set.ext_iff.1 hz z).2 ⟨hball (hseg hz1), hz2⟩).1).2
          (hc.interior.segment_subset (int w hw1) (int (-w) hw2) hz1)
      let F : E × ℝ → ℝ := fun v => f (v.2 • v.1)
      have hF : ContDiffAt ℝ n F (x, r⁻¹) :=
        ContDiffAt.comp (x, r⁻¹) (g := f) hfa (by fun_prop)
      have hFd : fderiv ℝ F (x, r⁻¹) (0, 1) = fderiv ℝ f p x := by
        have h1 : HasFDerivAt (fun v : E × ℝ => v.2 • v.1) _ (x, r⁻¹) :=
          (hasFDerivAt_snd (𝕜 := ℝ) (E := E) (F := ℝ) (p := (x, r⁻¹))).smul
            (hasFDerivAt_fst (𝕜 := ℝ) (E := E) (F := ℝ) (p := (x, r⁻¹)))
        have h3 : fderiv ℝ F (x, r⁻¹) = _ := (HasFDerivAt.comp (x, r⁻¹) (g := f) hfd h1).fderiv
        rw [h3]; simp
      have hinv : (fderiv ℝ F (x, r⁻¹) ∘SL ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
        have hne : (fderiv ℝ F (x, r⁻¹) ∘SL ContinuousLinearMap.inr ℝ E ℝ) 1 ≠ 0 := by
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hFd]
          rw [show x = r • p by rw [hp, smul_inv_smul₀ hrpos.ne'], map_smul, smul_eq_mul]
          exact mul_ne_zero hrpos.ne' htr
        exact ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hne), by ext; simp⟩
      have hψ := hF.contDiffAt_implicitFunction hn0 hinv
      have hψx := hF.implicitFunction_apply_self hn0 hinv
      have hiff := (hF.hasStrictFDerivAt hn0).eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv
      rw [← hF.implicitFunction_def hn0 hinv] at hiff
      set ψ := hF.implicitFunction hn0 hinv
      have hgc : Continuous (gauge K) := continuous_gauge hc hK0
      have ht : Tendsto (fun y : E => (y, (gauge K y)⁻¹)) (𝓝 x) (𝓝 (x, r⁻¹)) :=
        continuousAt_id.prodMk (hgc.continuousAt.inv₀ hrpos.ne')
      have ht2 : Tendsto (fun y : E => (gauge K y)⁻¹ • y) (𝓝 x) (𝓝 p) :=
        (hgc.continuousAt.inv₀ hrpos.ne').smul continuousAt_id
      have key : gauge K =ᶠ[𝓝 x] fun y => (ψ y)⁻¹ := by
        filter_upwards [ht.eventually hiff, ht2.eventually (hU.mem_nhds hpU),
          isOpen_ne.mem_nhds hx0] with y h1 h2 h3
        have h4 : F (y, (gauge K y)⁻¹) = F (x, r⁻¹) := by
          change f _ = f _; rw [hzero _ (hfr y h3) h2, hfp]
        rw [h1.1 h4, inv_inv]
      exact (ContDiffAt.congr_of_eventuallyEq (hψ.inv (hψx ▸ inv_ne_zero hrpos.ne')) key).contDiffWithinAt
    · intro hg p hp
      have hp1 := (gauge_eq_one_iff_mem_frontier hc hK0).2 hp
      have hp0 : p ≠ 0 := fun h => by simp [h] at hp1
      refine ⟨{0}ᶜ, isOpen_compl_singleton, hp0, fun x => gauge K x - 1, hg.sub contDiffOn_const, fun h => ?_, ?_⟩
      · have hd := (hg.contDiffAt (isOpen_compl_singleton.mem_nhds hp0)).differentiableAt hn0
        rw [fderiv_sub_const] at h
        have h1 : HasFDerivAt (gauge K) (0 : E →L[ℝ] ℝ) ((1 : ℝ) • p) := by
          rw [one_smul, ← h]; exact hd.hasFDerivAt
        have h3 := h1.comp_hasDerivAt (1 : ℝ) (by simpa using (hasDerivAt_id (1 : ℝ)).smul_const p)
        have h4 : HasDerivAt (fun s : ℝ => s) (0 : ℝ) 1 :=
          HasDerivAt.congr_of_eventuallyEq (by simpa using h3) <| by
            filter_upwards [lt_mem_nhds (zero_lt_one (α := ℝ))] with s hs
            simp [gauge_smul_of_nonneg hs.le, hp1]
        exact zero_ne_one (h4.unique (hasDerivAt_id (1 : ℝ)))
      · ext y; simp only [mem_inter_iff, mem_setOf_eq, sub_eq_zero,
          gauge_eq_one_iff_mem_frontier hc hK0]; exact and_comm
