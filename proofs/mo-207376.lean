import OMAStatements.S_mo_207376

open MeasureTheory Set Filter
open scoped Topology Interval

-- Source: Alexander, https://mathoverflow.net/questions/207376 and Igor Khavkine, https://mathoverflow.net/a/207393
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/db44745fe54ee04cff7a26e3f63501cd4bf82e2c/proofs/mo-207376.lean

private lemma hasDerivAt_J (p : ℝ) {α β : ℝ → ℝ}
    (hα : Continuous α) (hβ : Continuous β) :
    HasDerivAt
      (fun s : ℝ => ∫ x in (0 : ℝ)..1, (1 + s * α x) * |1 + s * α x| ^ (p - 2) * β x)
      (∫ x in (0 : ℝ)..1, (p - 1) * α x * β x) 0 := by
  obtain ⟨Mα0, hMα0⟩ := isCompact_Icc.exists_bound_of_continuousOn hα.continuousOn
  obtain ⟨Mβ0, hMβ0⟩ := isCompact_Icc.exists_bound_of_continuousOn hβ.continuousOn
  let Mα : ℝ := max Mα0 1
  let Mβ : ℝ := max Mβ0 0
  have hMα_pos : 0 < Mα := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMβ_nonneg : 0 ≤ Mβ := le_max_right _ _
  have hMα : ∀ x ∈ Icc (0 : ℝ) 1, ‖α x‖ ≤ Mα := fun x hx =>
    (hMα0 x hx).trans (le_max_left _ _)
  have hMβ : ∀ x ∈ Icc (0 : ℝ) 1, ‖β x‖ ≤ Mβ := fun x hx =>
    (hMβ0 x hx).trans (le_max_left _ _)
  let δ : ℝ := 1 / (2 * Mα)
  have hδ_pos : 0 < δ := by positivity
  let S : Set ℝ := Ioo (-δ) δ
  have hS : S ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hδ_pos) hδ_pos
  have hpos_on : ∀ s ∈ S, ∀ x ∈ Icc (0 : ℝ) 1,
      (1 / 2 : ℝ) ≤ 1 + s * α x ∧ 1 + s * α x ≤ 3 / 2 := by
    intro s hs x hx
    have hs_abs : |s| < δ := abs_lt.mpr hs
    have hmul : |s * α x| ≤ 1 / 2 := by
      calc |s * α x| = |s| * |α x| := abs_mul s (α x)
        _ ≤ δ * Mα := mul_le_mul hs_abs.le
            (by simpa [Real.norm_eq_abs] using hMα x hx) (abs_nonneg _) hδ_pos.le
        _ = 1 / 2 := by dsimp [δ]; field_simp
    have hmul' := abs_le.mp hmul
    constructor <;> linarith
  let F : ℝ → ℝ → ℝ := fun s x => (1 + s * α x) * |1 + s * α x| ^ (p - 2) * β x
  let F' : ℝ → ℝ → ℝ := fun s x => (p - 1) * (1 + s * α x) ^ (p - 2) * α x * β x
  let C : ℝ := |p - 1| * max ((1 / 2 : ℝ) ^ (p - 2)) ((3 / 2 : ℝ) ^ (p - 2)) * Mα * Mβ
  have hF_meas : ∀ᶠ s in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (F s) (volume.restrict (Ι (0 : ℝ) 1)) := by
    filter_upwards [hS] with s hs
    rw [uIoc_of_le zero_le_one]
    have hcont : ContinuousOn (F s) (Ioc (0 : ℝ) 1) := by
      have h1 : ContinuousOn (fun x => 1 + s * α x) (Ioc (0 : ℝ) 1) :=
        (continuous_const.add (continuous_const.mul hα)).continuousOn
      have h2 : ContinuousOn (fun x => |1 + s * α x| ^ (p - 2)) (Ioc (0 : ℝ) 1) :=
        (h1.abs).rpow_const fun x hx => Or.inl <| abs_ne_zero.mpr <| by
          linarith [(hpos_on s hs x (Ioc_subset_Icc_self hx)).1]
      exact (h1.mul h2).mul hβ.continuousOn
    exact hcont.aestronglyMeasurable measurableSet_Ioc
  have hF_int : IntervalIntegrable (F 0) volume (0 : ℝ) 1 := by
    have hF0 : F 0 = β := by ext x; simp [F]
    rw [hF0]
    exact hβ.intervalIntegrable 0 1
  have hF'_meas : AEStronglyMeasurable (F' 0) (volume.restrict (Ι (0 : ℝ) 1)) := by
    have hF'0 : F' 0 = fun x => (p - 1) * α x * β x := by ext x; simp [F']
    rw [hF'0]
    exact ((continuous_const.mul hα).mul hβ).aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂volume, x ∈ Ι (0 : ℝ) 1 → ∀ s ∈ S, ‖F' s x‖ ≤ C := by
    refine Eventually.of_forall fun x hx s hs => ?_
    have hxIcc : x ∈ Icc (0 : ℝ) 1 := by
      rw [uIoc_of_le zero_le_one] at hx
      exact Ioc_subset_Icc_self hx
    obtain ⟨hlo, hhi⟩ := hpos_on s hs x hxIcc
    have hpos : 0 < 1 + s * α x := by linarith
    have hrpow : |(1 + s * α x) ^ (p - 2)| ≤
        max ((1 / 2 : ℝ) ^ (p - 2)) ((3 / 2 : ℝ) ^ (p - 2)) := by
      rw [abs_of_pos (Real.rpow_pos_of_pos hpos _)]
      rcases le_total 0 (p - 2) with hp2 | hp2
      · exact (Real.rpow_le_rpow (by positivity) hhi hp2).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos (by positivity) hlo hp2).trans (le_max_left _ _)
    dsimp [F', C]
    simp only [abs_mul]
    have h1 := hrpow
    have h2 : |α x| ≤ Mα := by simpa [Real.norm_eq_abs] using hMα x hxIcc
    have h3 : |β x| ≤ Mβ := by simpa [Real.norm_eq_abs] using hMβ x hxIcc
    gcongr
  have bound_int : IntervalIntegrable (fun _ : ℝ => C) volume (0 : ℝ) 1 :=
    intervalIntegrable_const
  have h_diff : ∀ᵐ x ∂volume, x ∈ Ι (0 : ℝ) 1 →
      ∀ s ∈ S, HasDerivAt (fun s' => F s' x) (F' s x) s := by
    refine Eventually.of_forall fun x hx s hs => ?_
    have hxIcc : x ∈ Icc (0 : ℝ) 1 := by
      rw [uIoc_of_le zero_le_one] at hx
      exact Ioc_subset_Icc_self hx
    have hS_open : IsOpen S := isOpen_Ioo
    have hev : (fun s' => (1 + s' * α x) ^ (p - 1) * β x) =ᶠ[𝓝 s] (fun s' => F s' x) := by
      filter_upwards [hS_open.mem_nhds hs] with s' hs'
      have hpos' : 0 < 1 + s' * α x := by linarith [(hpos_on s' hs' x hxIcc).1]
      dsimp [F]
      rw [abs_of_pos hpos']
      have hrw : (1 + s' * α x) * (1 + s' * α x) ^ (p - 2) = (1 + s' * α x) ^ (p - 1) := by
        calc (1 + s' * α x) * (1 + s' * α x) ^ (p - 2)
            = (1 + s' * α x) ^ (1 : ℝ) * (1 + s' * α x) ^ (p - 2) := by rw [Real.rpow_one]
          _ = (1 + s' * α x) ^ (1 + (p - 2)) := (Real.rpow_add hpos' 1 (p - 2)).symm
          _ = (1 + s' * α x) ^ (p - 1) := by ring_nf
      rw [hrw]
    have hpos_s : 0 < 1 + s * α x := by linarith [(hpos_on s hs x hxIcc).1]
    have hlin : HasDerivAt (fun s' => 1 + s' * α x) (α x) s := by
      simpa using ((hasDerivAt_id s).mul_const (α x)).const_add 1
    have hpow : HasDerivAt (fun s' => (1 + s' * α x) ^ (p - 1))
        (α x * (p - 1) * (1 + s * α x) ^ (p - 1 - 1)) s :=
      hlin.rpow_const (Or.inl hpos_s.ne')
    have hmul : HasDerivAt (fun s' => (1 + s' * α x) ^ (p - 1) * β x)
        ((α x * (p - 1) * (1 + s * α x) ^ (p - 1 - 1)) * β x) s :=
      hpow.mul_const (β x)
    have hderiv_eq : (α x * (p - 1) * (1 + s * α x) ^ (p - 1 - 1)) * β x = F' s x := by
      dsimp [F']
      ring_nf
    rw [hderiv_eq] at hmul
    exact hmul.congr_of_eventuallyEq hev.symm
  have hmain :=
    (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      hS hF_meas hF_int hF'_meas h_bound bound_int h_diff).2
  have hF'0 : ∀ x, F' 0 x = (p - 1) * α x * β x := by
    intro x
    dsimp [F']
    simp
  simpa only [F, hF'0] using hmain

theorem OMA.solution : type_of% @OMA.S_mo_207376.main := by
  intro p hp ⟨Φ, hderiv_eq, hc2⟩
  let b : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let η : ℝ → ℝ := b
  let ψ : ℝ → ℝ := deriv η
  have hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η := b.contDiff
  have hη_supp : HasCompactSupport η := b.hasCompactSupport
  have hη_tsupp : tsupport η ⊆ Set.Ioo (0 : ℝ) 1 := by
    rw [show tsupport η = Metric.closedBall (1 / 2 : ℝ) (1 / 4) from b.tsupport_eq]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq] at hx
    obtain ⟨h1, h2⟩ := abs_le.mp hx
    constructor <;> linarith
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ := hη_smooth.deriv'
  have hψ_supp : HasCompactSupport ψ := hη_supp.deriv
  have hψ_tsupp : tsupport ψ ⊆ Set.Ioo (0 : ℝ) 1 :=
    tsupport_deriv_subset.trans hη_tsupp
  have hη0 : η 0 = 0 := Function.notMem_support.mp fun h => by
    have h' := hη_tsupp (subset_tsupport η h)
    linarith [h'.1]
  have hη1 : η 1 = 0 := Function.notMem_support.mp fun h => by
    have h' := hη_tsupp (subset_tsupport η h)
    linarith [h'.2]
  have hη_half : η (1 / 2) = 1 :=
    b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  let u₀ : ℝ → ℝ := id
  have hu₀_smooth : ContDiff ℝ (⊤ : ℕ∞) u₀ := contDiff_id
  let F : ℝ × ℝ → ℝ := fun q => Φ (fun x => u₀ x + q.1 * η x + q.2 * ψ x)
  have hF_c2 : ContDiffAt ℝ 2 F (0, 0) :=
    hc2 u₀ η ψ hu₀_smooth hη_smooth hη_supp hη_tsupp hψ_smooth hψ_supp hψ_tsupp
  have hsymm : fderiv ℝ (fderiv ℝ F) (0, 0) (1, 0) (0, 1) =
      fderiv ℝ (fderiv ℝ F) (0, 0) (0, 1) (1, 0) :=
    hF_c2.isSymmSndFDerivAt (by simp) (1, 0) (0, 1)
  obtain ⟨U, hU_nhds, hU_c2⟩ := hF_c2.contDiffOn (m := 2) (by simp) (by simp)
  let V : Set (ℝ × ℝ) := interior U
  have hV_open : IsOpen V := isOpen_interior
  have h00_V : (0, 0) ∈ V := mem_interior_iff_mem_nhds.mpr hU_nhds
  have hF_diff : ∀ q ∈ V, DifferentiableAt ℝ F q := fun q hq =>
    ((hU_c2 q (interior_subset hq)).contDiffAt
      (mem_interior_iff_mem_nhds.mp hq)).differentiableAt (by simp)
  have hF'_diff : DifferentiableAt ℝ (fderiv ℝ F) (0, 0) := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ F) (0, 0) :=
      hF_c2.fderiv_right (by norm_num [minSmoothness])
    exact h1.differentiableAt one_ne_zero
  -- The two orders of differentiation use the same affine line calculation.
  let line (q v : ℝ × ℝ) (t : ℝ) := (q.1 + t * v.1, q.2 + t * v.2)
  have line_zero (q v : ℝ × ℝ) : line q v 0 = q := by simp [line]
  have hline (q v : ℝ × ℝ) : HasDerivAt (line q v) v 0 := by
    simpa [line] using
      (((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add q.1).prodMk
        (((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add q.2)
  have mixed (a d : ℝ × ℝ) (φ χ : ℝ → ℝ)
      (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
      (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ioo (0 : ℝ) 1)
      (ha : ∀ x, a.1 * η x + a.2 * ψ x = φ x)
      (hd : ∀ x, d.1 * η x + d.2 * ψ x = χ x) :
      fderiv ℝ (fderiv ℝ F) (0, 0) a d =
        ∫ x in (0 : ℝ)..1, (p - 1) * deriv φ x * χ x := by
    have happly : HasFDerivAt (fun q : ℝ × ℝ => fderiv ℝ F q d)
        ((ContinuousLinearMap.apply ℝ ℝ d).comp (fderiv ℝ (fderiv ℝ F) (0, 0))) (0, 0) :=
      (ContinuousLinearMap.apply ℝ ℝ d).hasFDerivAt.comp (0, 0) hF'_diff.hasFDerivAt
    have hsec : HasDerivAt (fun t => fderiv ℝ F (line (0, 0) a t) d)
        (fderiv ℝ (fderiv ℝ F) (0, 0) a d) 0 :=
      happly.comp_hasDerivAt_of_eq 0 (hline (0, 0) a) (by simp [line_zero])
    have hφ' : ContDiff ℝ (⊤ : ℕ∞) (deriv φ) := hφ.deriv'
    have hJ := hasDerivAt_J p hφ'.continuous hχ.continuous
    refine hsec.unique (hJ.congr_of_eventuallyEq ?_)
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), line (0, 0) a t ∈ V :=
      (hline (0, 0) a).continuousAt.eventually
        (hV_open.mem_nhds (by rw [line_zero]; exact h00_V))
    filter_upwards [hev] with t ht
    let q := line (0, 0) a t
    let w : ℝ → ℝ := fun x => u₀ x + t * φ x
    have hw : ContDiff ℝ (⊤ : ℕ∞) w := hu₀_smooth.add (contDiff_const.mul hφ)
    have hdir : HasDerivAt (fun s => F (line q d s)) (fderiv ℝ F q d) 0 :=
      (hF_diff q ht).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hline q d) (by simp [line_zero])
    have hfun : (fun s => F (line q d s)) = (fun s => Φ (fun x => w x + s * χ x)) := by
      funext s
      dsimp [F, q, line, w]
      congr 1
      ext x
      rw [← ha x, ← hd x]
      ring
    rw [hfun] at hdir
    refine (hdir.unique (hderiv_eq w χ hw hχ hc hs)).trans ?_
    refine intervalIntegral.integral_congr fun x _ => ?_
    have hdx : HasDerivAt w (1 + t * deriv φ x) x :=
      (hasDerivAt_id x).add (((hφ.differentiable (by simp) x).hasDerivAt).const_mul t)
    rw [hdx.deriv]
  have hη_diff : ∀ x, HasDerivAt η (ψ x) x := fun x =>
    (hη_smooth.differentiable (by simp) x).hasDerivAt
  have hψ_diff : ∀ x, HasDerivAt ψ (deriv ψ x) x := fun x =>
    (hψ_smooth.differentiable (by simp) x).hasDerivAt
  have hψ_cont : Continuous ψ := hψ_smooth.continuous
  have hdψ_smooth : ContDiff ℝ (⊤ : ℕ∞) (deriv ψ) := hψ_smooth.deriv'
  have hdψ_cont : Continuous (deriv ψ) := hdψ_smooth.continuous
  have hη_cont : Continuous η := hη_smooth.continuous
  have heq_int : (∫ x in (0 : ℝ)..1, (p - 1) * ψ x * ψ x) =
      ∫ x in (0 : ℝ)..1, (p - 1) * deriv ψ x * η x := by
    rw [mixed (1, 0) (0, 1) η ψ hη_smooth hψ_smooth hψ_supp hψ_tsupp
          (by intro x; simp) (by intro x; simp),
        mixed (0, 1) (1, 0) ψ η hψ_smooth hη_smooth hη_supp hη_tsupp
          (by intro x; simp) (by intro x; simp)] at hsymm
    exact hsymm
  have hibp : ∫ x in (0 : ℝ)..1, deriv ψ x * η x + ψ x * ψ x = 0 := by
    have h := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
      hψ_cont.continuousOn hη_cont.continuousOn
      (fun x _ => hψ_diff x) (fun x _ => hη_diff x)
      (hdψ_cont.intervalIntegrable 0 1) (hψ_cont.intervalIntegrable 0 1)
    rw [hη0, hη1, mul_zero, mul_zero, sub_self] at h
    exact h
  have hint_sum : (∫ x in (0 : ℝ)..1, deriv ψ x * η x) + (∫ x in (0 : ℝ)..1, ψ x * ψ x) = 0 := by
    have hadd := intervalIntegral.integral_add (μ := volume)
      ((hdψ_cont.mul hη_cont).intervalIntegrable 0 1)
      ((hψ_cont.mul hψ_cont).intervalIntegrable 0 1)
    dsimp at hadd
    rw [← hadd]
    exact hibp
  have heq_mul : (p - 1) * (∫ x in (0 : ℝ)..1, ψ x * ψ x) =
      (p - 1) * (∫ x in (0 : ℝ)..1, deriv ψ x * η x) := by
    simpa only [mul_assoc, intervalIntegral.integral_const_mul] using heq_int
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hint_zero : ∫ x in (0 : ℝ)..1, ψ x * ψ x = 0 := by nlinarith
  have hpos_int : 0 < ∫ x in (0 : ℝ)..1, ψ x * ψ x := by
    have hsq_nonneg : ∀ x, 0 ≤ ψ x * ψ x := fun x => mul_self_nonneg (ψ x)
    have hsq_cont : Continuous (fun x => ψ x * ψ x) := hψ_cont.mul hψ_cont
    have hsq_int : IntervalIntegrable (fun x => ψ x * ψ x) volume (0 : ℝ) 1 :=
      hsq_cont.intervalIntegrable 0 1
    rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall hsq_nonneg) hsq_int]
    refine ⟨zero_lt_one, ?_⟩
    by_contra h0
    have hmeas0 : volume (Function.support (fun x => ψ x * ψ x) ∩ Ioo (0 : ℝ) 1) = 0 :=
      le_antisymm ((measure_mono (Set.inter_subset_inter_right _ Ioo_subset_Ioc_self)).trans
        (le_of_not_gt h0)) bot_le
    have hopen : IsOpen (Function.support (fun x => ψ x * ψ x) ∩ Ioo (0 : ℝ) 1) :=
      (isOpen_ne_fun hsq_cont continuous_const).inter isOpen_Ioo
    have hψ_zero : ∀ x ∈ Ioo (0 : ℝ) 1, ψ x = 0 := by
      intro x hx
      by_contra hne
      have hx_mem : x ∈ Function.support (fun x => ψ x * ψ x) ∩ Ioo (0 : ℝ) 1 :=
        ⟨Function.mem_support.mpr (mul_self_ne_zero.mpr hne), hx⟩
      have hpos_m : 0 < volume (Function.support (fun x => ψ x * ψ x) ∩ Ioo (0 : ℝ) 1) :=
        hopen.measure_pos volume ⟨x, hx_mem⟩
      exact hpos_m.ne' hmeas0
    have hftc : η (1 / 2) - η 0 = ∫ x in (0 : ℝ)..(1 / 2 : ℝ), ψ x :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hη_diff x) (hψ_cont.intervalIntegrable 0 (1 / 2))).symm
    have hzero_half : ∫ x in (0 : ℝ)..(1 / 2 : ℝ), ψ x = 0 := by
      rw [intervalIntegral.integral_of_le (by norm_num)]
      refine setIntegral_eq_zero_of_ae_eq_zero ?_
      exact Eventually.of_forall fun x hx => hψ_zero x ⟨hx.1, hx.2.trans_lt (by norm_num)⟩
    rw [hη_half, hη0, sub_zero, hzero_half] at hftc
    norm_num at hftc
  linarith
