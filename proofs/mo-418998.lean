import OMAStatements.S_mo_418998
import Mathlib
open Set MeasureTheory OMA.S_mo_418998

private theorem center_eq (p q : Plane → ℝ) {R : ℝ} (hR : 0 < R)
    (hp : ContinuousOn p (Metric.ball 0 R)) (hq : ContinuousOn q (Metric.ball 0 R))
    (h : ∀ r ∈ Ioo 0 R, (∫ z in Metric.ball 0 r, p z) = ∫ z in Metric.ball 0 r, q z) : p 0 = q 0 := by
  by_contra he
  let d := p 0 - q 0
  let f z := d * (p z - q z)
  have hc : ContinuousOn f (Metric.ball 0 R) := continuousOn_const.mul (hp.sub hq)
  have h0 : 0 < f 0 := mul_self_pos.mpr (sub_ne_zero.mpr he)
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp
    (hc.continuousAt (Metric.ball_mem_nhds _ hR) (Ioi_mem_nhds h0))
  obtain ⟨r,hr,he'⟩ := exists_between (lt_min hδ hR)
  obtain ⟨hrδ,hrR⟩ := lt_min_iff.mp he'
  have hi {g : Plane → ℝ} (hg : ContinuousOn g (Metric.ball 0 R)) :
      IntegrableOn g (Metric.ball 0 r) :=
    ((hg.mono (Metric.closedBall_subset_ball hrR)).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall
  have pos (z) (hz : z ∈ Metric.ball 0 r) : 0 < f z := hs (Metric.ball_subset_ball hrδ.le hz)
  have hh : 0 < ∫ z in Metric.ball 0 r, f z := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae _ (hi hc)).mpr
    · exact (Metric.measure_ball_pos _ _ hr).trans_le
        (measure_mono fun z hz => ⟨(pos z hz).ne',hz⟩)
    · filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz using (pos z hz).le
  simp only [f,integral_const_mul,integral_sub (hi hp) (hi hq),h r ⟨hr,hrR⟩,
    sub_self,mul_zero,lt_self_iff_false] at hh

theorem OMA.solution : type_of% @OMA.S_mo_418998.main := by
  intro E F _ _ _ _ U V f J K ω η hU hV hf hfd hω hη hJ hK hs ht hex hd x hx
  let A := fderiv ℝ f x
  have hdiag (v : E) : A (J x v) = K (f x) (A v) ∧ η (f x) (A v) (A (J x v)) = ω x v (J x v) := by
    obtain ⟨R, hR, u, hu, hv, hmaps, hud, hj⟩ := hex x hx v
    have hz : (0 : Plane) ∈ Metric.ball 0 R := Metric.mem_ball_self hR
    obtain ⟨hk, ha⟩ := hd R u hR hmaps hud hj
    have hcomp : fderiv ℝ (f ∘ u) 0 = A.comp (fderiv ℝ u 0) := by
      rw [fderiv_comp 0 ((hfd.differentiableOn one_ne_zero _ (hmaps hz)).differentiableAt (hU.mem_nhds (hmaps hz))) ((hud.differentiableOn one_ne_zero _ hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)), hu]
    have he : fderiv ℝ u 0 Complex.I = J x v := by simpa [rot, hu, hv] using hj 0 hz 1
    have hcd : ContDiffOn ℝ 1 (f ∘ u) (Metric.ball 0 R) := hfd.comp hud hmaps
    have du := hud.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl
    have dfu := hcd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl
    constructor
    · simpa [rot, hu, hv, he, hcomp] using hk 0 hz 1
    · have e := center_eq _ _ hR (
            ((hω.comp hud.continuousOn hmaps).clm_apply (du.clm_apply continuousOn_const)).clm_apply (du.clm_apply continuousOn_const)) (
            ((hη.comp (hcd.continuousOn) (hf.comp hmaps)).clm_apply (dfu.clm_apply continuousOn_const)).clm_apply (dfu.clm_apply continuousOn_const)) ha
      simpa [hu, hv, he, hcomp] using e.symm
  have hb (v w : E) : η (f x) (A v) (A (J x w)) = ω x v (J x w) := by
    have h := (hdiag (v + w)).2
    simp only [map_add, ContinuousLinearMap.add_apply] at h
    have hh : η (f x) (A v) (A (J x w)) = η (f x) (A w) (A (J x v)) := by
      rw [(hdiag w).1, (hdiag v).1]; exact ht _ (hf hx) _ _
    linarith [hh, hs x hx v w, (hdiag v).2, (hdiag w).2]
  intro v w
  simpa [map_neg, hJ x hx w] using hb v (-(J x w))
