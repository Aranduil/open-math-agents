import OMAReductions.R_mo_304034_R1
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_304034
open MeasureTheory Manifold Filter Topology
open scoped ContDiff Convolution Classical

noncomputable section

namespace OMA.P_mo_304034_R1_H1

variable {n : ℕ} {Y : Type} [MetricSpace Y] [ChartedSpace (Model n) Y]

/-! ### Section 1: Biholomorphic invariance and compactness bounds for `metric` -/

lemma metric_zero_left (h : Model n → ℝ) (x v : Model n) :
    metric h x 0 v = 0 := by
  simp [metric]

lemma metric_smul_both (h : Model n → ℝ) (x : Model n) (t : ℝ) (u v : Model n) :
    metric h x (t • u) (t • v) = t ^ 2 * metric h x u v := by
  unfold metric
  have hI : Complex.I • (t • u) = t • (Complex.I • u) := by
    ext i; simp [Complex.real_smul]; ring
  have hIv : Complex.I • (t • v) = t • (Complex.I • v) := by
    ext i; simp [Complex.real_smul]; ring
  rw [hI, hIv]
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

lemma metric_neg_both (h : Model n → ℝ) (x u v : Model n) :
    metric h x (-u) (-v) = metric h x u v := by
  have := metric_smul_both h x (-1) u v
  simpa using this

lemma metric_nonneg_of_pos (h : Model n → ℝ) (x : Model n)
    (hpos : ∀ v : Model n, v ≠ 0 → 0 < metric h x v v) (v : Model n) :
    0 ≤ metric h x v v := by
  by_cases hv : v = 0
  · subst hv; simp [metric]
  · exact le_of_lt (hpos v hv)

lemma metric_continuousOn {h : Model n → ℝ} {U : Set (Model n)}
    (hh : ContDiffOn ℝ ∞ h U) (hU : IsOpen U) :
    ContinuousOn (fun p : Model n × Model n => metric h p.1 p.2 p.2) (U ×ˢ Set.univ) := by
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ h) U := by
    have := hh.fderiv_of_isOpen hU (m := ∞) (by simp)
    simpa using this
  have h2 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ h)) U := by
    have := h1.fderiv_of_isOpen hU (m := ∞) (by simp)
    simpa using this
  have hcontD : ContinuousOn (fderiv ℝ (fderiv ℝ h)) U := h2.continuousOn
  have h_eval1 : ContinuousOn (fun p : Model n × Model n =>
      fderiv ℝ (fderiv ℝ h) p.1 p.2 p.2) (U ×ˢ Set.univ) := by
    have hD1 : ContinuousOn (fun p : Model n × Model n =>
        fderiv ℝ (fderiv ℝ h) p.1 p.2) (U ×ˢ Set.univ) :=
      isBoundedBilinearMap_apply.continuous.comp_continuousOn
        ((hcontD.comp continuousOn_fst (fun p hp => hp.1)).prodMk continuousOn_snd)
    exact isBoundedBilinearMap_apply.continuous.comp_continuousOn
      (hD1.prodMk continuousOn_snd)
  have h_eval2 : ContinuousOn (fun p : Model n × Model n =>
      fderiv ℝ (fderiv ℝ h) p.1 (Complex.I • p.2) (Complex.I • p.2)) (U ×ˢ Set.univ) := by
    have hI : ContinuousOn (fun p : Model n × Model n => Complex.I • p.2) (U ×ˢ Set.univ) :=
      (continuous_const_smul Complex.I).comp_continuousOn continuousOn_snd
    have hD1 : ContinuousOn (fun p : Model n × Model n =>
        fderiv ℝ (fderiv ℝ h) p.1 (Complex.I • p.2)) (U ×ˢ Set.univ) :=
      isBoundedBilinearMap_apply.continuous.comp_continuousOn
        ((hcontD.comp continuousOn_fst (fun p hp => hp.1)).prodMk hI)
    exact isBoundedBilinearMap_apply.continuous.comp_continuousOn (hD1.prodMk hI)
  exact (h_eval1.add h_eval2).div_const 2

lemma metric_comp_biholo [IsManifold 𝓘(ℂ, Model n) ∞ Y] {f : Y → ℝ}
    (hf : ∀ c : Chart n Y, ContDiffOn ℝ ∞ (f ∘ c.val.symm) c.val.target)
    (c d : Chart n Y) {x : Model n} (hx : x ∈ c.val.target)
    (hxd : c.val.symm x ∈ d.val.source) (v : Model n) :
    let T := d.val ∘ c.val.symm
    metric (f ∘ c.val.symm) x v v =
      metric (f ∘ d.val.symm) (T x) (fderiv ℝ T x v) (fderiv ℝ T x v) := by
  intro T
  have hT_mem : c.val.symm.trans d.val ∈ contDiffGroupoid ∞ 𝓘(ℂ, Model n) :=
    StructureGroupoid.compatible (contDiffGroupoid ∞ 𝓘(ℂ, Model n)) c.property d.property
  have hT_cd : ContDiffOn ℂ ∞ T (c.val.symm.trans d.val).source := by
    have := (mem_groupoid_of_pregroupoid).mp hT_mem
    simpa [T, contDiffPregroupoid] using this.1
  have hx_src : x ∈ (c.val.symm.trans d.val).source := ⟨hx, hxd⟩
  have hsrc_open : IsOpen (c.val.symm.trans d.val).source :=
    (c.val.symm.trans d.val).open_source
  have hT_at : ContDiffAt ℂ ∞ T x := hT_cd.contDiffAt (hsrc_open.mem_nhds hx_src)
  have hT_atR : ContDiffAt ℝ ∞ T x := hT_at.restrict_scalars ℝ
  have hTx_tgt : T x ∈ d.val.target := d.val.map_source hxd
  have hd_at : ContDiffAt ℝ ∞ (f ∘ d.val.symm) (T x) :=
    (hf d).contDiffAt (d.val.open_target.mem_nhds hTx_tgt)
  have heq : f ∘ c.val.symm =ᶠ[𝓝 x] (f ∘ d.val.symm) ∘ T := by
    filter_upwards [hsrc_open.mem_nhds hx_src] with y hy
    simp only [Function.comp_apply, T]
    have hy2 : c.val.symm y ∈ d.val.source := hy.2
    rw [d.val.left_inv hy2]
  have h_fderiv_eq : fderiv ℝ (f ∘ c.val.symm) =ᶠ[𝓝 x]
      fun y => (fderiv ℝ (f ∘ d.val.symm) (T y)).comp (fderiv ℝ T y) := by
    have h1 : fderiv ℝ (f ∘ c.val.symm) =ᶠ[𝓝 x] fderiv ℝ ((f ∘ d.val.symm) ∘ T) :=
      heq.fderiv
    have hT_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ T y := by
      filter_upwards [hsrc_open.mem_nhds hx_src] with y hy
      exact ((hT_cd.contDiffAt (hsrc_open.mem_nhds hy)).restrict_scalars ℝ).differentiableAt (by simp)
    have hd_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (f ∘ d.val.symm) (T y) := by
      filter_upwards [hsrc_open.mem_nhds hx_src] with y hy
      have hTy_tgt : T y ∈ d.val.target := d.val.map_source hy.2
      exact ((hf d).contDiffAt (d.val.open_target.mem_nhds hTy_tgt)).differentiableAt (by simp)
    filter_upwards [h1, hT_ev, hd_ev] with y hy hTy hdy
    rw [hy]
    exact fderiv_comp y hdy hTy
  have hD2 : fderiv ℝ (fderiv ℝ (f ∘ c.val.symm)) x =
      fderiv ℝ (fun y => (fderiv ℝ (f ∘ d.val.symm) (T y)).comp (fderiv ℝ T y)) x :=
    h_fderiv_eq.fderiv_eq
  have h_hd1 : HasFDerivAt (fun y => fderiv ℝ (f ∘ d.val.symm) (T y))
      ((fderiv ℝ (fderiv ℝ (f ∘ d.val.symm)) (T x)).comp (fderiv ℝ T x)) x := by
    have hhd' : ContDiffAt ℝ ∞ (fderiv ℝ (f ∘ d.val.symm)) (T x) := by
      simpa using hd_at.fderiv_right (m := ∞) (by simp)
    exact (hhd'.differentiableAt (by simp)).hasFDerivAt.comp x
      (hT_atR.differentiableAt (by simp)).hasFDerivAt
  have h_T1 : HasFDerivAt (fun y => fderiv ℝ T y) (fderiv ℝ (fderiv ℝ T) x) x := by
    have hT' : ContDiffAt ℝ ∞ (fderiv ℝ T) x := by
      simpa using hT_atR.fderiv_right (m := ∞) (by simp)
    exact (hT'.differentiableAt (by simp)).hasFDerivAt
  have hcomp_deriv := h_hd1.clm_comp h_T1
  have hD2_apply : ∀ u w : Model n,
      fderiv ℝ (fderiv ℝ (f ∘ c.val.symm)) x u w =
        fderiv ℝ (fderiv ℝ (f ∘ d.val.symm)) (T x) (fderiv ℝ T x u) (fderiv ℝ T x w) +
        fderiv ℝ (f ∘ d.val.symm) (T x) (fderiv ℝ (fderiv ℝ T) x u w) := by
    intro u w
    rw [hD2, hcomp_deriv.fderiv]
    simp [ContinuousLinearMap.compL]
    ring
  have hT_clin : ∀ u : Model n, fderiv ℝ T x (Complex.I • u) = Complex.I • fderiv ℝ T x u := by
    intro u
    have hC := (hT_at.differentiableAt (by simp)).hasFDerivAt
    have hR := hC.restrictScalars ℝ
    rw [hR.fderiv]
    simp
  have hT2_eq_C : ∀ u w : Model n,
      fderiv ℝ (fderiv ℝ T) x u w = fderiv ℂ (fderiv ℂ T) x u w := by
    intro u w
    have hfeq : (fun y => fderiv ℝ T y w) =ᶠ[𝓝 x] (fun y => fderiv ℂ T y w) := by
      filter_upwards [hsrc_open.mem_nhds hx_src] with y hy
      have hCy := ((hT_cd.contDiffAt (hsrc_open.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
      rw [(hCy.restrictScalars ℝ).fderiv, hCy.fderiv]
      rfl
    have h1 : HasFDerivAt (fun y => fderiv ℝ T y w)
        ((fderiv ℝ (fderiv ℝ T) x).flip w) x := by
      simpa using h_T1.clm_apply (hasFDerivAt_const w x)
    have hTC' : ContDiffAt ℂ ∞ (fderiv ℂ T) x := by
      simpa using hT_at.fderiv_right (m := ∞) (by simp)
    have h2C : HasFDerivAt (fun y => fderiv ℂ T y w)
        ((fderiv ℂ (fderiv ℂ T) x).flip w) x := by
      simpa using (hTC'.differentiableAt (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const w x)
    have h2R : HasFDerivAt (fun y => fderiv ℂ T y w)
        (((fderiv ℂ (fderiv ℂ T) x).flip w).restrictScalars ℝ) x := h2C.restrictScalars ℝ
    have hfe := hfeq.fderiv_eq (𝕜 := ℝ)
    rw [h1.fderiv, h2R.fderiv] at hfe
    have := congrArg (fun L : Model n →L[ℝ] Model n => L u) hfe
    simpa using this
  have hT2_I : fderiv ℝ (fderiv ℝ T) x (Complex.I • v) (Complex.I • v) =
      -(fderiv ℝ (fderiv ℝ T) x v v) := by
    rw [hT2_eq_C, hT2_eq_C]
    simp only [map_smul, ContinuousLinearMap.coe_smul', Pi.smul_apply]
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  unfold metric
  dsimp only
  rw [hD2_apply v v, hD2_apply (Complex.I • v) (Complex.I • v), hT_clin v, hT2_I, map_neg]
  ring

lemma metric_bounds_on_compact {h : Model n → ℝ} {U K : Set (Model n)}
    (hh : ContDiffOn ℝ ∞ h U) (hU : IsOpen U)
    (hpos : ∀ x ∈ U, ∀ v : Model n, v ≠ 0 → 0 < metric h x v v)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ x ∈ K, ∀ v : Model n, c₁ * ‖v‖ ^ 2 ≤ metric h x v v ∧ metric h x v v ≤ c₂ * ‖v‖ ^ 2) ∧
    (∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ K, ∀ y ∈ U, ‖y - x‖ < δ → ∀ v : Model n,
        metric h y v v ≤ (1 + η) * metric h x v v) := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨⟨1, 1, zero_lt_one, zero_lt_one, fun x _ v => ?_⟩,
      fun η hη => ⟨1, zero_lt_one, fun x _ y _ _ v => ?_⟩⟩
    · have hv : v = 0 := Subsingleton.elim _ _
      rw [hv, metric_zero_left, norm_zero]; norm_num
    · have hv : v = 0 := Subsingleton.elim _ _
      rw [hv, metric_zero_left, metric_zero_left]; simp
  have hS_comp : IsCompact (Metric.sphere (0 : Model n) 1) := isCompact_sphere 0 1
  have hS_ne : (Metric.sphere (0 : Model n) 1).Nonempty := by
    refine ⟨axis (⟨0, Nat.pos_of_ne_zero hn⟩, false), ?_⟩
    rw [Metric.mem_sphere, dist_zero_right]
    rw [Pi.norm_def]
    have h1 : Finset.univ.sup (fun i : Fin n => ‖axis (⟨0, Nat.pos_of_ne_zero hn⟩, false) i‖₊) = 1 := by
      apply le_antisymm
      · refine Finset.sup_le fun i _ => ?_
        dsimp [axis]; split_ifs <;> simp
      · refine Finset.le_sup_of_le (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hn⟩) ?_
        simp [axis]
    simp [h1]
  have hcont := metric_continuousOn hh hU
  by_cases hKne : K.Nonempty
  · have hKS_comp : IsCompact (K ×ˢ Metric.sphere (0 : Model n) 1) := hK.prod hS_comp
    have hKS_ne : (K ×ˢ Metric.sphere (0 : Model n) 1).Nonempty := hKne.prod hS_ne
    have hcontKS : ContinuousOn (fun p : Model n × Model n => metric h p.1 p.2 p.2)
        (K ×ˢ Metric.sphere (0 : Model n) 1) :=
      hcont.mono (Set.prod_mono hKU (Set.subset_univ _))
    obtain ⟨pmin, hpmin_mem, hpmin⟩ := hKS_comp.exists_isMinOn hKS_ne hcontKS
    obtain ⟨pmax, hpmax_mem, hpmax⟩ := hKS_comp.exists_isMaxOn hKS_ne hcontKS
    have hpmin_ne : pmin.2 ≠ 0 := by
      intro h0; have := hpmin_mem.2; simp [h0] at this
    have hc1_pos : 0 < metric h pmin.1 pmin.2 pmin.2 := hpos pmin.1 (hKU hpmin_mem.1) pmin.2 hpmin_ne
    have hpmax_ne : pmax.2 ≠ 0 := by
      intro h0; have := hpmax_mem.2; simp [h0] at this
    have hc2_pos : 0 < metric h pmax.1 pmax.2 pmax.2 := hpos pmax.1 (hKU hpmax_mem.1) pmax.2 hpmax_ne
    generalize hc1_eq : metric h pmin.1 pmin.2 pmin.2 = c₁ at hc1_pos
    generalize hc2_eq : metric h pmax.1 pmax.2 pmax.2 = c₂ at hc2_pos
    have hpmin' : ∀ x ∈ K, ∀ w ∈ Metric.sphere (0 : Model n) 1, c₁ ≤ metric h x w w := by
      intro x hx w hw
      rw [← hc1_eq]
      exact isMinOn_iff.mp hpmin (x, w) ⟨hx, hw⟩
    have hpmax' : ∀ x ∈ K, ∀ w ∈ Metric.sphere (0 : Model n) 1, metric h x w w ≤ c₂ := by
      intro x hx w hw
      rw [← hc2_eq]
      exact isMaxOn_iff.mp hpmax (x, w) ⟨hx, hw⟩
    have hbounds : ∀ x ∈ K, ∀ v : Model n,
        c₁ * ‖v‖ ^ 2 ≤ metric h x v v ∧ metric h x v v ≤ c₂ * ‖v‖ ^ 2 := by
      intro x hx v
      by_cases hv : v = 0
      · subst hv; simp [metric_zero_left]
      · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
        set w := ‖v‖⁻¹ • v
        have hw : w ∈ Metric.sphere (0 : Model n) 1 := by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ hnv.ne']
        have hv_eq : v = ‖v‖ • w := by
          simp [w, smul_smul, mul_inv_cancel₀ hnv.ne']
        have hm_eq : metric h x v v = ‖v‖ ^ 2 * metric h x w w := by
          conv_lhs => rw [hv_eq]
          exact metric_smul_both h x ‖v‖ w w
        have hlo : c₁ ≤ metric h x w w := hpmin' x hx w hw
        have hhi : metric h x w w ≤ c₂ := hpmax' x hx w hw
        rw [hm_eq]
        constructor
        · nlinarith [sq_nonneg ‖v‖]
        · nlinarith [sq_nonneg ‖v‖]
    refine ⟨⟨c₁, c₂, hc1_pos, hc2_pos, hbounds⟩, fun η hη => ?_⟩
    -- Uniform continuity on a compact thickening of K
    obtain ⟨r₀, hr₀, hr₀_sub⟩ := hK.exists_cthickening_subset_open hU hKU
    have hK' : IsCompact (Metric.cthickening r₀ K) := hK.cthickening
    have huc : UniformContinuousOn (fun p : Model n × Model n => metric h p.1 p.2 p.2)
        (Metric.cthickening r₀ K ×ˢ Metric.sphere (0 : Model n) 1) :=
      (hK'.prod hS_comp).uniformContinuousOn_of_continuous
        (hcont.mono (Set.prod_mono hr₀_sub (Set.subset_univ _)))
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := huc (η * c₁) (mul_pos hη hc1_pos)
    refine ⟨min r₀ δ₁, lt_min hr₀ hδ₁, fun x hx y hy hxy v => ?_⟩
    by_cases hv : v = 0
    · subst hv; simp [metric_zero_left]
    · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
      set w := ‖v‖⁻¹ • v
      have hw : w ∈ Metric.sphere (0 : Model n) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hnv.ne']
      have hy_th : y ∈ Metric.cthickening r₀ K :=
        Metric.thickening_subset_cthickening r₀ K (Metric.mem_thickening_iff.mpr
          ⟨x, hx, by rw [dist_eq_norm]; exact lt_of_lt_of_le hxy (min_le_left _ _)⟩)
      have hx_th : x ∈ Metric.cthickening r₀ K :=
        Metric.thickening_subset_cthickening r₀ K (Metric.mem_thickening_iff.mpr ⟨x, hx, by simp [hr₀]⟩)
      have hdist_p : dist (y, w) (x, w) < δ₁ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
        exact lt_of_lt_of_le hxy (min_le_right _ _)
      have hdiff := hδ₁_spec (y, w) ⟨hy_th, hw⟩ (x, w) ⟨hx_th, hw⟩ hdist_p
      rw [Real.dist_eq] at hdiff
      have hlo : c₁ ≤ metric h x w w := hpmin' x hx w hw
      have hmw : metric h y w w ≤ (1 + η) * metric h x w w := by
        have hle := (abs_lt.mp hdiff).2
        nlinarith
      have hv_eq : v = ‖v‖ • w := by simp [w, smul_smul, mul_inv_cancel₀ hnv.ne']
      have hmy : metric h y v v = ‖v‖ ^ 2 * metric h y w w := by
        conv_lhs => rw [hv_eq]; exact metric_smul_both h y ‖v‖ w w
      have hmx : metric h x v v = ‖v‖ ^ 2 * metric h x w w := by
        conv_lhs => rw [hv_eq]; exact metric_smul_both h x ‖v‖ w w
      rw [hmy, hmx]
      nlinarith [sq_nonneg ‖v‖]
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    exact ⟨⟨1, 1, zero_lt_one, zero_lt_one, fun x hx => False.elim hx⟩,
      fun _ _ => ⟨1, zero_lt_one, fun x hx => False.elim hx⟩⟩

/-! ### Section 2: Chart-segment chains and intrinsic distance -/

def Step (n : ℕ) [ChartedSpace (Model n) Y] (f : Y → ℝ) (p q : Y) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∃ (c : Chart n Y) (x y : Model n),
    x ∈ c.val.target ∧ y ∈ c.val.target ∧
    c.val.symm x = p ∧ c.val.symm y = q ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • x + t • y ∈ c.val.target) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      Real.sqrt (metric (f ∘ c.val.symm) ((1 - t) • x + t • y) (y - x) (y - x)) ≤ L)

lemma Step.symm {f : Y → ℝ} {p q : Y} {L : ℝ} (h : Step n f p q L) : Step n f q p L := by
  rcases h with ⟨hL, c, x, y, hx, hy, hxp, hyq, hseg, hlen⟩
  refine ⟨hL, c, y, x, hy, hx, hyq, hxp, fun t ht => ?_, fun t ht => ?_⟩
  · have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have heq : (1 - t) • y + t • x = (1 - (1 - t)) • x + (1 - t) • y := by module
    rw [heq]; exact hseg (1 - t) ht'
  · have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have heq : (1 - t) • y + t • x = (1 - (1 - t)) • x + (1 - t) • y := by module
    have hv : x - y = -(y - x) := by abel
    rw [heq, hv, metric_neg_both]
    exact hlen (1 - t) ht'

lemma Step.split {f : Y → ℝ} {p q : Y} {L : ℝ} (h : Step n f p q L)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∃ z : Y, Step n f p z (s * L) ∧ Step n f z q ((1 - s) * L) := by
  rcases h with ⟨hL, c, x, y, hx, hy, hxp, hyq, hseg, hlen⟩
  set m := (1 - s) • x + s • y
  have hm : m ∈ c.val.target := hseg s hs
  refine ⟨c.val.symm m, ?_, ?_⟩
  · refine ⟨mul_nonneg hs.1 hL, c, x, m, hx, hm, hxp, rfl, fun t ht => ?_, fun t ht => ?_⟩
    · have hts : t * s ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg ht.1 hs.1, mul_le_one₀ ht.2 hs.1 hs.2⟩
      have heq : (1 - t) • x + t • m = (1 - t * s) • x + (t * s) • y := by
        dsimp [m]; module
      rw [heq]; exact hseg (t * s) hts
    · have hts : t * s ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg ht.1 hs.1, mul_le_one₀ ht.2 hs.1 hs.2⟩
      have heq : (1 - t) • x + t • m = (1 - t * s) • x + (t * s) • y := by
        dsimp [m]; module
      have hv : m - x = s • (y - x) := by dsimp [m]; module
      rw [heq, hv, metric_smul_both, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.1]
      exact mul_le_mul_of_nonneg_left (hlen (t * s) hts) hs.1
  · refine ⟨mul_nonneg (sub_nonneg.mpr hs.2) hL, c, m, y, hm, hy, rfl, hyq,
      fun t ht => ?_, fun t ht => ?_⟩
    · have hts : s + t * (1 - s) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by nlinarith [ht.1, hs.1, hs.2], by nlinarith [ht.2, hs.1, hs.2]⟩
      have heq : (1 - t) • m + t • y =
          (1 - (s + t * (1 - s))) • x + (s + t * (1 - s)) • y := by
        dsimp [m]; module
      rw [heq]; exact hseg (s + t * (1 - s)) hts
    · have hts : s + t * (1 - s) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by nlinarith [ht.1, hs.1, hs.2], by nlinarith [ht.2, hs.1, hs.2]⟩
      have heq : (1 - t) • m + t • y =
          (1 - (s + t * (1 - s))) • x + (s + t * (1 - s)) • y := by
        dsimp [m]; module
      have hv : y - m = (1 - s) • (y - x) := by dsimp [m]; module
      rw [heq, hv, metric_smul_both, Real.sqrt_mul (sq_nonneg (1 - s)),
        Real.sqrt_sq (sub_nonneg.mpr hs.2)]
      exact mul_le_mul_of_nonneg_left (hlen (s + t * (1 - s)) hts) (sub_nonneg.mpr hs.2)

lemma Step.dist_le {f : Y → ℝ} (hf : potential n f) {p q : Y} {L : ℝ} (h : Step n f p q L) :
    dist p q ≤ 2 * L := by
  rcases h with ⟨hL, c, x, y, hx, hy, hxp, hyq, hseg, hlen⟩
  set seg : ℝ → Model n := fun t => (1 - t) • x + t • y
  set g : ℝ → ℝ := fun t => dist (c.val.symm (seg 0)) (c.val.symm (seg t)) - 2 * t * L
  have hseg_cont : Continuous seg := by fun_prop
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    have h1 : ContinuousOn (fun t => c.val.symm (seg t)) (Set.Icc 0 1) :=
      c.val.continuousOn_invFun.comp hseg_cont.continuousOn (fun t ht => hseg t ht)
    exact ((continuous_const.dist continuous_id).comp_continuousOn h1).sub (by fun_prop)
  set A := {t ∈ Set.Icc (0 : ℝ) 1 | g t ≤ 0}
  have h0A : (0 : ℝ) ∈ A := by
    refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
    simp [g]
  have hA_bdd : BddAbove A := ⟨1, fun t ht => ht.1.2⟩
  set s := sSup A
  have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_csSup hA_bdd h0A, csSup_le ⟨0, h0A⟩ fun t ht => ht.1.2⟩
  have hA_closed : IsClosed A :=
    hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hsA : s ∈ A := hA_closed.csSup_mem ⟨0, h0A⟩ hA_bdd
  have hs_eq_one : s = 1 := by
    by_contra hne
    have hs_lt : s < 1 := lt_of_le_of_ne hs_mem.2 hne
    obtain ⟨r, hr, hr_spec⟩ := ((hf.2 c).2 (seg s) (hseg s hs_mem)).2
    have hstep_pos : ∃ δ > 0, s + δ ≤ 1 ∧ dist (seg s) (seg (s + δ)) < r := by
      have hsub : ∀ δ : ℝ, seg (s + δ) - seg s = δ • (y - x) := by
        intro δ; dsimp [seg]; module
      refine ⟨min ((1 - s) / 2) (r / (2 * (‖y - x‖ + 1))), ?_, ?_, ?_⟩
      · exact lt_min (by linarith) (div_pos hr (by positivity))
      · linarith [min_le_left ((1 - s) / 2) (r / (2 * (‖y - x‖ + 1)))]
      · rw [dist_comm, dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg
          (le_of_lt (lt_min (by linarith) (div_pos hr (by positivity))))]
        have h1 : min ((1 - s) / 2) (r / (2 * (‖y - x‖ + 1))) ≤ r / (2 * (‖y - x‖ + 1)) :=
          min_le_right _ _
        have h2 : 0 < ‖y - x‖ + 1 := by positivity
        have h3 : r / (2 * (‖y - x‖ + 1)) * ‖y - x‖ < r := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) h3
    obtain ⟨δ, hδ, hsδ_le, hdist_r⟩ := hstep_pos
    have hsδ_mem : s + δ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs_mem.1], hsδ_le⟩
    have hloc := hr_spec (seg (s + δ)) (hseg (s + δ) hsδ_mem) hdist_r
    have hsub : seg (s + δ) - seg s = δ • (y - x) := by dsimp [seg]; module
    rw [hsub, metric_smul_both, Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq (le_of_lt hδ)] at hloc
    have hstep_bound : dist (c.val.symm (seg s)) (c.val.symm (seg (s + δ))) ≤ 2 * δ * L := by
      have := hlen s hs_mem
      nlinarith
    have hgsδ : g (s + δ) ≤ 0 := by
      have htri := dist_triangle (c.val.symm (seg 0)) (c.val.symm (seg s)) (c.val.symm (seg (s + δ)))
      have hgs : g s ≤ 0 := hsA.2
      dsimp [g] at hgs ⊢
      linarith
    have hle : s + δ ≤ s := le_csSup hA_bdd ⟨hsδ_mem, hgsδ⟩
    linarith
  have hg1 : g 1 ≤ 0 := by rw [← hs_eq_one]; exact hsA.2
  have h0 : seg 0 = x := by simp [seg]
  have h1 : seg 1 = y := by simp [seg]
  dsimp [g] at hg1
  rw [h0, h1, hxp, hyq] at hg1
  linarith

inductive Chain (n : ℕ) [ChartedSpace (Model n) Y] (f : Y → ℝ) : Y → Y → ℝ → Prop
  | nil (p : Y) : Chain n f p p 0
  | cons {p q r : Y} {L₁ L₂ : ℝ} : Step n f p q L₁ → Chain n f q r L₂ → Chain n f p r (L₁ + L₂)

lemma Chain.nonneg {f : Y → ℝ} {p q : Y} {L : ℝ} (h : Chain n f p q L) : 0 ≤ L := by
  induction h with
  | nil _ => exact le_rfl
  | cons h1 _ ih => exact add_nonneg h1.1 ih

lemma Chain.trans {f : Y → ℝ} {p q r : Y} {L₁ L₂ : ℝ}
    (h1 : Chain n f p q L₁) (h2 : Chain n f q r L₂) : Chain n f p r (L₁ + L₂) := by
  induction h1 with
  | nil _ => simpa using h2
  | cons hs _ ih =>
    rw [add_assoc]
    exact Chain.cons hs (ih h2)

lemma Chain.single {f : Y → ℝ} {p q : Y} {L : ℝ} (h : Step n f p q L) : Chain n f p q L := by
  have := Chain.cons h (Chain.nil q)
  simpa using this

lemma Chain.symm {f : Y → ℝ} {p q : Y} {L : ℝ} (h : Chain n f p q L) : Chain n f q p L := by
  induction h with
  | nil _ => exact Chain.nil _
  | cons hs _ ih =>
    rw [add_comm]
    exact ih.trans (Chain.single hs.symm)

lemma Chain.dist_le {f : Y → ℝ} (hf : potential n f) {p q : Y} {L : ℝ} (h : Chain n f p q L) :
    dist p q ≤ 2 * L := by
  induction h with
  | nil _ => simp
  | @cons p q r L₁ L₂ hs _ ih =>
    have h1 := hs.dist_le hf
    have htri := dist_triangle p q r
    linarith

lemma Chain.intermediate {f : Y → ℝ} {p q : Y} {L : ℝ} (h : Chain n f p q L) :
    ∀ R : ℝ, 0 ≤ R → R ≤ L → ∃ z : Y, Chain n f p z R ∧ Chain n f z q (L - R) := by
  induction h with
  | nil p =>
    intro R hR0 hR1
    have hR : R = 0 := le_antisymm hR1 hR0
    subst hR
    exact ⟨p, Chain.nil p, by simpa using Chain.nil p⟩
  | @cons p q r L₁ L₂ hs ht ih =>
    intro R hR0 hRle
    by_cases hRL1 : R ≤ L₁
    · by_cases hL1 : L₁ = 0
      · have hR : R = 0 := le_antisymm (by linarith) hR0
        subst hR
        refine ⟨p, Chain.nil p, ?_⟩
        simpa using Chain.cons hs ht
      · have hL1_pos : 0 < L₁ := lt_of_le_of_ne hs.1 (Ne.symm hL1)
        have hs_mem : R / L₁ ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hR0 (le_of_lt hL1_pos), (div_le_one hL1_pos).mpr hRL1⟩
        obtain ⟨z, hz1, hz2⟩ := hs.split hs_mem
        have hm1 : R / L₁ * L₁ = R := div_mul_cancel₀ R hL1
        have hm2 : (1 - R / L₁) * L₁ = L₁ - R := by field_simp
        rw [hm1] at hz1
        rw [hm2] at hz2
        refine ⟨z, Chain.single hz1, ?_⟩
        have hsum : L₁ + L₂ - R = (L₁ - R) + L₂ := by ring
        rw [hsum]
        exact Chain.cons hz2 ht
    · push Not at hRL1
      obtain ⟨z, hz1, hz2⟩ := ih (R - L₁) (by linarith) (by linarith)
      refine ⟨z, ?_, ?_⟩
      · have hsum : L₁ + (R - L₁) = R := by ring
        rw [← hsum]
        exact Chain.cons hs hz1
      · have hsub : L₂ - (R - L₁) = L₁ + L₂ - R := by ring
        rwa [hsub] at hz2

def Reachable (n : ℕ) [ChartedSpace (Model n) Y] (f : Y → ℝ) (p q : Y) : Prop :=
  ∃ L : ℝ, Chain n f p q L

def Comp (n : ℕ) [ChartedSpace (Model n) Y] (f : Y → ℝ) (p : Y) : Set Y :=
  {q | Reachable n f p q}

def chainDist (n : ℕ) [ChartedSpace (Model n) Y] (f : Y → ℝ) (p q : Y) : ℝ :=
  sInf {L : ℝ | Chain n f p q L}

lemma Reachable.refl (f : Y → ℝ) (p : Y) : Reachable n f p p := ⟨0, Chain.nil p⟩
lemma Reachable.symm {f : Y → ℝ} {p q : Y} (h : Reachable n f p q) : Reachable n f q p :=
  let ⟨L, hL⟩ := h; ⟨L, hL.symm⟩
lemma Reachable.trans {f : Y → ℝ} {p q r : Y} (h1 : Reachable n f p q) (h2 : Reachable n f q r) :
    Reachable n f p r :=
  let ⟨L₁, hL₁⟩ := h1; let ⟨L₂, hL₂⟩ := h2; ⟨L₁ + L₂, hL₁.trans hL₂⟩

lemma chainDist_nonneg (f : Y → ℝ) (p q : Y) : 0 ≤ chainDist n f p q := by
  apply Real.sInf_nonneg
  intro L hL
  exact hL.nonneg

lemma chainDist_le_of_chain {f : Y → ℝ} {p q : Y} {L : ℝ} (h : Chain n f p q L) :
    chainDist n f p q ≤ L := by
  apply csInf_le ⟨0, fun _ h' => h'.nonneg⟩ h

lemma chainDist_self (f : Y → ℝ) (p : Y) : chainDist n f p p = 0 :=
  le_antisymm (chainDist_le_of_chain (Chain.nil p)) (chainDist_nonneg f p p)

lemma chainDist_comm (f : Y → ℝ) (p q : Y) : chainDist n f p q = chainDist n f q p := by
  unfold chainDist
  congr 1
  ext L
  exact ⟨fun h => h.symm, fun h => h.symm⟩

lemma chainDist_triangle {f : Y → ℝ} {p q r : Y}
    (h1 : Reachable n f p q) (h2 : Reachable n f q r) :
    chainDist n f p r ≤ chainDist n f p q + chainDist n f q r := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨L₁, hL₁, hL₁_lt⟩ := (csInf_lt_iff ⟨0, fun _ h => h.nonneg⟩ h1).mp
    (lt_add_of_pos_right (chainDist n f p q) (half_pos hε))
  obtain ⟨L₂, hL₂, hL₂_lt⟩ := (csInf_lt_iff ⟨0, fun _ h => h.nonneg⟩ h2).mp
    (lt_add_of_pos_right (chainDist n f q r) (half_pos hε))
  have hle := chainDist_le_of_chain (hL₁.trans hL₂)
  linarith

lemma dist_le_two_mul_chainDist {f : Y → ℝ} (hf : potential n f) {p q : Y}
    (h : Reachable n f p q) : dist p q ≤ 2 * chainDist n f p q := by
  have hle : dist p q / 2 ≤ chainDist n f p q := by
    apply le_csInf h
    intro L hL
    have := hL.dist_le hf
    linarith
  linarith

lemma exists_step_near {f : Y → ℝ} (hf : potential n f) (c : Chart n Y)
    {x : Model n} (hx : x ∈ c.val.target) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, Metric.ball x δ ⊆ c.val.target ∧
      ∀ y ∈ Metric.ball x δ,
        Step n f (c.val.symm x) (c.val.symm y)
          ((1 + η) * Real.sqrt (metric (f ∘ c.val.symm) x (y - x) (y - x))) := by
  have hη2 : 0 < (1 + η) ^ 2 - 1 := by nlinarith
  have h_open := c.val.open_target
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp h_open x hx
  have hbm := metric_bounds_on_compact (hf.2 c).1 h_open
    (fun z hz => ((hf.2 c).2 z hz).1) isCompact_singleton (Set.singleton_subset_iff.mpr hx)
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := hbm.2 ((1 + η) ^ 2 - 1) hη2
  refine ⟨min r₁ δ₁, lt_min hr₁ hδ₁, ?_, fun y hy => ?_⟩
  · exact (Metric.ball_subset_ball (min_le_left _ _)).trans hr₁_sub
  · have hy_r1 : y ∈ Metric.ball x r₁ := Metric.ball_subset_ball (min_le_left _ _) hy
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • x + t • y ∈ Metric.ball x (min r₁ δ₁) := by
      intro t ht
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : (1 - t) • x + t • y - x = t • (y - x) := by module
      rw [hsub, norm_smul, Real.norm_of_nonneg ht.1]
      have hy_lt : ‖y - x‖ < min r₁ δ₁ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hy_lt
    refine ⟨mul_nonneg (by linarith) (Real.sqrt_nonneg _), c, x, y, hx, hr₁_sub hy_r1, rfl, rfl,
      fun t ht => (Metric.ball_subset_ball (min_le_left _ _)).trans hr₁_sub (hseg t ht),
      fun t ht => ?_⟩
    set z := (1 - t) • x + t • y
    have hz_mem : z ∈ c.val.target :=
      (Metric.ball_subset_ball (min_le_left _ _)).trans hr₁_sub (hseg t ht)
    have hz_norm : ‖z - x‖ < δ₁ := by
      have := hseg t ht
      rw [Metric.mem_ball, dist_eq_norm] at this
      exact lt_of_lt_of_le this (min_le_right _ _)
    have hbound := hδ₁_spec x (Set.mem_singleton x) z hz_mem hz_norm (y - x)
    have h1 : 1 + ((1 + η) ^ 2 - 1) = (1 + η) ^ 2 := by ring
    rw [h1] at hbound
    have hsq : Real.sqrt (metric (f ∘ c.val.symm) z (y - x) (y - x)) ≤
        Real.sqrt ((1 + η) ^ 2 * metric (f ∘ c.val.symm) x (y - x) (y - x)) :=
      Real.sqrt_le_sqrt hbound
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)] at hsq

lemma isOpen_comp {f : Y → ℝ} (hf : potential n f) (p : Y) : IsOpen (Comp n f p) := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  let c : Chart n Y := ⟨chartAt (Model n) q, chart_mem_atlas (Model n) q⟩
  have hq_src : q ∈ c.val.source := mem_chart_source (Model n) q
  have hxq : c.val q ∈ c.val.target := c.val.map_source hq_src
  obtain ⟨δ, hδ, hsub, hstep⟩ := exists_step_near hf c hxq zero_lt_one
  have hmem : c.val ⁻¹' Metric.ball (c.val q) δ ∩ c.val.source ∈ 𝓝 q := by
    have h1 : ContinuousAt c.val q := c.val.continuousAt hq_src
    exact Filter.inter_mem (h1.preimage_mem_nhds (Metric.ball_mem_nhds _ hδ))
      (c.val.open_source.mem_nhds hq_src)
  refine Filter.mem_of_superset hmem ?_
  intro z hz
  have hz_ball : c.val z ∈ Metric.ball (c.val q) δ := hz.1
  have hst := hstep (c.val z) hz_ball
  rw [c.val.left_inv hq_src, c.val.left_inv hz.2] at hst
  exact hq.trans ⟨_, Chain.single hst⟩

lemma isClosed_comp {f : Y → ℝ} (hf : potential n f) (p : Y) : IsClosed (Comp n f p) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro q hq
  refine Filter.mem_of_superset ((isOpen_comp hf q).mem_nhds (Reachable.refl f q)) ?_
  intro z hz hzp
  exact hq (hzp.trans hz.symm)

lemma continuousOn_chainDist {f : Y → ℝ} (hf : potential n f) (y₀ : Y) :
    ContinuousOn (chainDist n f y₀) (Comp n f y₀) := by
  intro q hq
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  let c : Chart n Y := ⟨chartAt (Model n) q, chart_mem_atlas (Model n) q⟩
  have hq_src : q ∈ c.val.source := mem_chart_source (Model n) q
  have hxq : c.val q ∈ c.val.target := c.val.map_source hq_src
  obtain ⟨δ, hδ, hsub, hstep⟩ := exists_step_near hf c hxq zero_lt_one
  have hbm := metric_bounds_on_compact (hf.2 c).1 c.val.open_target
    (fun z hz => ((hf.2 c).2 z hz).1) isCompact_singleton (Set.singleton_subset_iff.mpr hxq)
  obtain ⟨_, c₂, _, hc2_pos, hc2_spec⟩ := hbm.1
  set δ' := min δ (ε / (4 * Real.sqrt c₂ + 1))
  have hδ' : 0 < δ' := lt_min hδ (div_pos hε (by positivity))
  have hnhds : c.val ⁻¹' Metric.ball (c.val q) δ' ∩ c.val.source ∈ 𝓝 q := by
    have h1 : ContinuousAt c.val q := c.val.continuousAt hq_src
    exact Filter.inter_mem (h1.preimage_mem_nhds (Metric.ball_mem_nhds _ hδ'))
      (c.val.open_source.mem_nhds hq_src)
  refine Filter.mem_of_superset (nhdsWithin_le_nhds hnhds) ?_
  intro z hz
  have hz_ball : c.val z ∈ Metric.ball (c.val q) δ :=
    Metric.ball_subset_ball (min_le_left _ _) hz.1
  have hst := hstep (c.val z) hz_ball
  rw [c.val.left_inv hq_src, c.val.left_inv hz.2] at hst
  have hreach_qz : Reachable n f q z := ⟨_, Chain.single hst⟩
  have hcd_le : chainDist n f q z ≤
      2 * Real.sqrt (metric (f ∘ c.val.symm) (c.val q) (c.val z - c.val q) (c.val z - c.val q)) := by
    have := chainDist_le_of_chain (Chain.single hst)
    linarith
  have hm_le : metric (f ∘ c.val.symm) (c.val q) (c.val z - c.val q) (c.val z - c.val q) ≤
      c₂ * ‖c.val z - c.val q‖ ^ 2 :=
    (hc2_spec (c.val q) (Set.mem_singleton _) (c.val z - c.val q)).2
  have hsq_le : Real.sqrt (metric (f ∘ c.val.symm) (c.val q) (c.val z - c.val q) (c.val z - c.val q)) ≤
      Real.sqrt c₂ * ‖c.val z - c.val q‖ := by
    calc Real.sqrt _ ≤ Real.sqrt (c₂ * ‖c.val z - c.val q‖ ^ 2) := Real.sqrt_le_sqrt hm_le
      _ = Real.sqrt c₂ * ‖c.val z - c.val q‖ := by
          rw [Real.sqrt_mul (le_of_lt hc2_pos), Real.sqrt_sq (norm_nonneg _)]
  have hnorm_lt : ‖c.val z - c.val q‖ < ε / (4 * Real.sqrt c₂ + 1) := by
    have h1 : dist (c.val z) (c.val q) < δ' := hz.1
    rw [dist_eq_norm] at h1
    exact lt_of_lt_of_le h1 (min_le_right _ _)
  have hcd_lt : chainDist n f q z < ε := by
    have h1 : 2 * (Real.sqrt c₂ * ‖c.val z - c.val q‖) < ε := by
      have hpos : 0 < 4 * Real.sqrt c₂ + 1 := by positivity
      have hmul : 2 * Real.sqrt c₂ * (ε / (4 * Real.sqrt c₂ + 1)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ hpos]
        nlinarith [Real.sqrt_nonneg c₂]
      have hle2 : 2 * Real.sqrt c₂ * ‖c.val z - c.val q‖ ≤
          2 * Real.sqrt c₂ * (ε / (4 * Real.sqrt c₂ + 1)) :=
        mul_le_mul_of_nonneg_left (le_of_lt hnorm_lt) (by positivity)
      linarith
    linarith
  show dist (chainDist n f y₀ z) (chainDist n f y₀ q) < ε
  rw [Real.dist_eq, abs_lt]
  have htri1 := chainDist_triangle hq hreach_qz
  have htri2 := chainDist_triangle (hq.trans hreach_qz) hreach_qz.symm
  rw [chainDist_comm f z q] at htri2
  exact ⟨by linarith, by linarith⟩

/-! ### Section 3: Hopf-Rinow (closed `chainDist`-balls are compact) -/

lemma isClosed_closedChainBall {f : Y → ℝ} (hf : potential n f) (y₀ : Y) (R : ℝ) :
    IsClosed {q ∈ Comp n f y₀ | chainDist n f y₀ q ≤ R} := by
  exact (continuousOn_chainDist hf y₀).preimage_isClosed_of_isClosed
    (isClosed_comp hf y₀) isClosed_Iic

lemma exists_compact_closedChainBall {f : Y → ℝ} (hf : potential n f) (p : Y) :
    ∃ r > 0, IsCompact {q ∈ Comp n f p | chainDist n f p q ≤ r} := by
  let c : Chart n Y := ⟨chartAt (Model n) p, chart_mem_atlas (Model n) p⟩
  have hp_src : p ∈ c.val.source := mem_chart_source (Model n) p
  have hxp : c.val p ∈ c.val.target := c.val.map_source hp_src
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp c.val.open_target (c.val p) hxp
  have hcb_sub : Metric.closedBall (c.val p) (δ / 2) ⊆ c.val.target :=
    (Metric.closedBall_subset_ball (by linarith)).trans hsub
  have hK_comp : IsCompact (c.val.symm '' Metric.closedBall (c.val p) (δ / 2)) :=
    (isCompact_closedBall (c.val p) (δ / 2)).image_of_continuousOn
      (c.val.continuousOn_invFun.mono hcb_sub)
  have hK_nhds : c.val.symm '' Metric.closedBall (c.val p) (δ / 2) ∈ 𝓝 p := by
    have hcont : ContinuousAt c.val p := c.val.continuousAt hp_src
    have hpre : c.val ⁻¹' Metric.closedBall (c.val p) (δ / 2) ∩ c.val.source ∈ 𝓝 p :=
      Filter.inter_mem (hcont.preimage_mem_nhds (Metric.closedBall_mem_nhds _ (half_pos hδ)))
        (c.val.open_source.mem_nhds hp_src)
    refine Filter.mem_of_superset hpre ?_
    intro z hz
    exact ⟨c.val z, hz.1, c.val.left_inv hz.2⟩
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.mp hK_nhds
  refine ⟨ρ / 3, by positivity, ?_⟩
  refine hK_comp.of_isClosed_subset (isClosed_closedChainBall hf p (ρ / 3)) ?_
  intro q hq
  apply hρ_sub
  rw [Metric.mem_ball, dist_comm]
  have hreach : Reachable n f p q := hq.1
  have hd := dist_le_two_mul_chainDist hf hreach
  linarith [hq.2]

theorem isCompact_closedChainBall [CompleteSpace Y] {f : Y → ℝ} (hf : potential n f)
    (y₀ : Y) (R : ℝ) :
    IsCompact {q ∈ Comp n f y₀ | chainDist n f y₀ q ≤ R} := by
  by_cases hR0 : R < 0
  · have hempty : {q ∈ Comp n f y₀ | chainDist n f y₀ q ≤ R} = ∅ := by
      ext q; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro _; exact lt_of_lt_of_le hR0 (chainDist_nonneg f y₀ q)
    rw [hempty]; exact isCompact_empty
  push Not at hR0
  set S : Set ℝ := {r : ℝ | 0 ≤ r ∧ IsCompact {q ∈ Comp n f y₀ | chainDist n f y₀ q ≤ r}}
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨le_rfl, ?_⟩
    have heq : {q ∈ Comp n f y₀ | chainDist n f y₀ q ≤ 0} = {y₀} := by
      ext q; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · intro hq
        have hreach : Reachable n f y₀ q := hq.1
        have hd := dist_le_two_mul_chainDist hf hreach
        have h0 : dist y₀ q = 0 := le_antisymm (by linarith [hq.2]) dist_nonneg
        exact (dist_eq_zero.mp h0).symm
      · rintro rfl
        exact ⟨Reachable.refl f q, by rw [chainDist_self]⟩
    rw [heq]; exact isCompact_singleton
  have hnot_bdd : ¬ BddAbove S := by
    intro hbdd
    set Rstar := sSup S
    have hRstar_nonneg : 0 ≤ Rstar := le_csSup hbdd h0S
    set Kstar := {q ∈ Comp n f y₀ | chainDist n f y₀ q ≤ Rstar}
    have hKstar_comp : IsCompact Kstar := by
      rw [isCompact_iff_totallyBounded_isComplete]
      refine ⟨?_, (isClosed_closedChainBall hf y₀ Rstar).isComplete⟩
      rw [Metric.totallyBounded_iff]
      intro ε hε
      by_cases hsmall : Rstar ≤ ε / 4
      · refine ⟨{y₀}, Set.finite_singleton y₀, ?_⟩
        intro q hq
        simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, exists_eq_left,
          Metric.mem_ball, dist_comm]
        have hreach : Reachable n f y₀ q := hq.1
        have hd := dist_le_two_mul_chainDist hf hreach
        linarith [hq.2]
      · push Not at hsmall
        obtain ⟨R', hR'S, hR'_gt⟩ := (lt_csSup_iff hbdd ⟨0, h0S⟩).mp
          (show Rstar - ε / 4 < Rstar by linarith)
        have hK'_tb := hR'S.2.totallyBounded
        rw [Metric.totallyBounded_iff] at hK'_tb
        obtain ⟨t, ht_fin, ht_cov⟩ := hK'_tb (ε / 2) (half_pos hε)
        refine ⟨t, ht_fin, fun q hq => ?_⟩
        have hcd_lt : chainDist n f y₀ q < R' + ε / 4 := by linarith [hq.2]
        have hreach : Reachable n f y₀ q := hq.1
        obtain ⟨L, hL_ch, hL_lt⟩ := (csInf_lt_iff ⟨0, fun _ h => h.nonneg⟩ hreach).mp hcd_lt
        by_cases hLR' : L ≤ R'
        · have hqK' : q ∈ {q ∈ Comp n f y₀ | chainDist n f y₀ q ≤ R'} :=
            ⟨hq.1, le_trans (chainDist_le_of_chain hL_ch) hLR'⟩
          have hmem := ht_cov hqK'
          simp only [Set.mem_iUnion, exists_prop] at hmem ⊢
          rcases hmem with ⟨p, hp, hdist⟩
          exact ⟨p, hp, Metric.ball_subset_ball (by linarith) hdist⟩
        · push Not at hLR'
          obtain ⟨z, hz1, hz2⟩ := hL_ch.intermediate R' hR'S.1 (le_of_lt hLR')
          have hzK' : z ∈ {q ∈ Comp n f y₀ | chainDist n f y₀ q ≤ R'} :=
            ⟨⟨R', hz1⟩, chainDist_le_of_chain hz1⟩
          have hmem := ht_cov hzK'
          simp only [Set.mem_iUnion, exists_prop] at hmem ⊢
          rcases hmem with ⟨p, hp, hdist_pz⟩
          refine ⟨p, hp, ?_⟩
          rw [Metric.mem_ball] at hdist_pz ⊢
          have hzq := hz2.dist_le hf
          have htri := dist_triangle q z p
          rw [dist_comm q z] at htri
          linarith
    choose r hr_pos hr_comp using fun p : Kstar => exists_compact_closedChainBall hf p.1
    set U : Kstar → Set Y := fun p => {q ∈ Comp n f y₀ | chainDist n f p.1 q < r p / 2}
    have hU_open : ∀ p : Kstar, IsOpen (U p) := by
      intro p
      have hcont : ContinuousOn (chainDist n f p.1) (Comp n f p.1) := continuousOn_chainDist hf p.1
      have hp_reach : Reachable n f y₀ p.1 := p.2.1
      have hcomp_eq : Comp n f y₀ = Comp n f p.1 := by
        ext q; exact ⟨fun hq => hp_reach.symm.trans hq, fun hq => hp_reach.trans hq⟩
      have h1 : IsOpen (Comp n f p.1 ∩ (chainDist n f p.1) ⁻¹' Set.Iio (r p / 2)) :=
        hcont.isOpen_inter_preimage (isOpen_comp hf p.1) isOpen_Iio
      simpa [U, hcomp_eq, Set.inter_def] using h1
    have hKstar_cov : Kstar ⊆ ⋃ p : Kstar, U p := by
      intro p hp
      refine Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hp.1, ?_⟩
      rw [chainDist_self]; exact half_pos (hr_pos ⟨p, hp⟩)
    obtain ⟨F, hF_cov⟩ := hKstar_comp.elim_finite_subcover U hU_open hKstar_cov
    have hF_ne : F.Nonempty := by
      have hy0 : y₀ ∈ Kstar := ⟨Reachable.refl f y₀, by rw [chainDist_self]; exact hRstar_nonneg⟩
      have hmem := hF_cov hy0
      simp only [Set.mem_iUnion, exists_prop] at hmem
      rcases hmem with ⟨p, hpF, _⟩
      exact ⟨p, hpF⟩
    set η := F.inf' hF_ne (fun p => r p / 2)
    have hη_pos : 0 < η := by
      rw [Finset.lt_inf'_iff]
      intro p _
      exact half_pos (hr_pos p)
    have hbig_comp : IsCompact {q ∈ Comp n f y₀ | chainDist n f y₀ q ≤ Rstar + η / 2} := by
      have hunion_comp : IsCompact (⋃ p ∈ F, {q ∈ Comp n f p.1 | chainDist n f p.1 q ≤ r p}) :=
        F.isCompact_biUnion fun p _ => hr_comp p
      refine hunion_comp.of_isClosed_subset (isClosed_closedChainBall hf y₀ (Rstar + η / 2)) ?_
      intro q hq
      have hcd_lt : chainDist n f y₀ q < Rstar + η := by linarith [hq.2]
      have hreach : Reachable n f y₀ q := hq.1
      obtain ⟨L, hL_ch, hL_lt⟩ := (csInf_lt_iff ⟨0, fun _ h => h.nonneg⟩ hreach).mp hcd_lt
      by_cases hLR : L ≤ Rstar
      · have hqK : q ∈ Kstar := ⟨hq.1, le_trans (chainDist_le_of_chain hL_ch) hLR⟩
        have hmem := hF_cov hqK
        simp only [Set.mem_iUnion, exists_prop] at hmem ⊢
        rcases hmem with ⟨p, hpF, hqU⟩
        have hp_reach : Reachable n f y₀ p.1 := p.2.1
        refine ⟨p, hpF, hp_reach.symm.trans hqU.1, le_of_lt (lt_trans hqU.2 (by linarith [hr_pos p]))⟩
      · push Not at hLR
        obtain ⟨z, hz1, hz2⟩ := hL_ch.intermediate Rstar hRstar_nonneg (le_of_lt hLR)
        have hzK : z ∈ Kstar := ⟨⟨Rstar, hz1⟩, chainDist_le_of_chain hz1⟩
        have hmem := hF_cov hzK
        simp only [Set.mem_iUnion, exists_prop] at hmem ⊢
        rcases hmem with ⟨p, hpF, hzU⟩
        have hp_reach : Reachable n f y₀ p.1 := p.2.1
        refine ⟨p, hpF, hp_reach.symm.trans hreach, ?_⟩
        have hpz : Reachable n f p.1 z := hp_reach.symm.trans hzU.1
        have hzq : Reachable n f z q := ⟨L - Rstar, hz2⟩
        have htri := chainDist_triangle hpz hzq
        have hzq_le : chainDist n f z q ≤ L - Rstar := chainDist_le_of_chain hz2
        have hη_le : η ≤ r p / 2 := Finset.inf'_le _ hpF
        linarith [hzU.2]
    have hmemS : Rstar + η / 2 ∈ S := ⟨by linarith, hbig_comp⟩
    have hle := le_csSup hbdd hmemS
    linarith
  rw [not_bddAbove_iff] at hnot_bdd
  obtain ⟨R', hR'S, hR'_gt⟩ := hnot_bdd R
  exact hR'S.2.of_isClosed_subset (isClosed_closedChainBall hf y₀ R)
    (fun q hq => ⟨hq.1, le_trans hq.2 (le_of_lt hR'_gt)⟩)

/-! ### Section 4: Smooth product bump and local Euclidean mollification -/

def bump1D (r : ℝ) (hr : 0 < r) : ContDiffBump (0 : ℝ) where
  rIn := r / 4
  rOut := r / 2
  rIn_pos := by linarith
  rIn_lt_rOut := by linarith

def prodBump (n : ℕ) (r : ℝ) (hr : 0 < r) (z : Model n) : ℝ :=
  ∏ j : Fin n, (bump1D r hr (z j).re) * (bump1D r hr (z j).im)

lemma prodBump_contDiff (n : ℕ) (r : ℝ) (hr : 0 < r) :
    ContDiff ℝ ∞ (prodBump n r hr) := by
  unfold prodBump
  have hterm : ∀ j : Fin n, ContDiff ℝ ∞ (fun z : Model n => (bump1D r hr (z j).re) * (bump1D r hr (z j).im)) := by
    intro j
    have hre : ContDiff ℝ ∞ (fun z : Model n => (z j).re) :=
      Complex.reCLM.contDiff.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j).contDiff
    have him : ContDiff ℝ ∞ (fun z : Model n => (z j).im) :=
      Complex.imCLM.contDiff.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j).contDiff
    exact ((bump1D r hr).contDiff.comp hre).mul ((bump1D r hr).contDiff.comp him)
  suffices ∀ s : Finset (Fin n), ContDiff ℝ ∞ (fun z : Model n => ∏ j ∈ s, (bump1D r hr (z j).re) * (bump1D r hr (z j).im)) from
    this Finset.univ
  intro s
  induction s using Finset.cons_induction with
  | empty => simpa using contDiff_const
  | cons a s ha ih =>
    simp only [Finset.prod_cons]
    exact (hterm a).mul ih

lemma prodBump_nonneg (n : ℕ) (r : ℝ) (hr : 0 < r) (z : Model n) :
    0 ≤ prodBump n r hr z := by
  unfold prodBump
  exact Finset.prod_nonneg fun j _ => mul_nonneg (bump1D r hr).nonneg (bump1D r hr).nonneg

lemma prodBump_le_one (n : ℕ) (r : ℝ) (hr : 0 < r) (z : Model n) :
    prodBump n r hr z ≤ 1 := by
  unfold prodBump
  exact Finset.prod_le_one (fun j _ => mul_nonneg (bump1D r hr).nonneg (bump1D r hr).nonneg)
    (fun j _ => mul_le_one₀ (bump1D r hr).le_one (bump1D r hr).nonneg (bump1D r hr).le_one)

lemma prodBump_eq_one_of_norm_le (n : ℕ) (r : ℝ) (hr : 0 < r) {z : Model n}
    (hz : ‖z‖ ≤ r / 4) : prodBump n r hr z = 1 := by
  unfold prodBump
  refine Finset.prod_eq_one fun j _ => ?_
  have hj : ‖z j‖ ≤ r / 4 := le_trans (norm_le_pi_norm z j) hz
  have hre : (z j).re ∈ Metric.closedBall (0 : ℝ) (bump1D r hr).rIn := by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact le_trans (Complex.abs_re_le_norm (z j)) hj
  have him : (z j).im ∈ Metric.closedBall (0 : ℝ) (bump1D r hr).rIn := by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact le_trans (Complex.abs_im_le_norm (z j)) hj
  rw [(bump1D r hr).one_of_mem_closedBall hre, (bump1D r hr).one_of_mem_closedBall him, mul_one]

lemma prodBump_eq_zero_of_norm_ge (n : ℕ) (r : ℝ) (hr : 0 < r) {z : Model n}
    (hz : r ≤ ‖z‖) : prodBump n r hr z = 0 := by
  have hpi : ∃ j : Fin n, r ≤ ‖z j‖ := by
    by_contra hno
    push Not at hno
    have hlt : ‖z‖ < r := by
      rw [pi_norm_lt_iff hr]
      exact hno
    linarith
  obtain ⟨j, hj⟩ := hpi
  have htri : ‖z j‖ ≤ |(z j).re| + |(z j).im| := by
    have hdecomp : z j = ((z j).re : ℂ) + ((z j).im : ℂ) * Complex.I := (Complex.re_add_im (z j)).symm
    calc ‖z j‖ = ‖((z j).re : ℂ) + ((z j).im : ℂ) * Complex.I‖ := by rw [← hdecomp]
      _ ≤ ‖((z j).re : ℂ)‖ + ‖((z j).im : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |(z j).re| + |(z j).im| := by simp
  unfold prodBump
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  by_cases hre : r / 2 ≤ |(z j).re|
  · have h0 : bump1D r hr (z j).re = 0 := by
      apply (bump1D r hr).zero_of_le_dist
      simpa [bump1D, Real.dist_eq] using hre
    rw [h0, zero_mul]
  · have him : r / 2 ≤ |(z j).im| := by linarith
    have h0 : bump1D r hr (z j).im = 0 := by
      apply (bump1D r hr).zero_of_le_dist
      simpa [bump1D, Real.dist_eq] using him
    rw [h0, mul_zero]

lemma prodBump_hasCompactSupport (n : ℕ) (r : ℝ) (hr : 0 < r) :
    HasCompactSupport (prodBump n r hr) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Model n) r) ?_
  intro z hz
  rw [Function.mem_support] at hz
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  push Not at hgt
  exact hz (prodBump_eq_zero_of_norm_ge n r hr (le_of_lt hgt))

lemma prodBump_integral_pos (n : ℕ) (r : ℝ) (hr : 0 < r) :
    0 < ∫ z : Model n, prodBump n r hr z := by
  have hint : Integrable (prodBump n r hr) volume :=
    (prodBump_contDiff n r hr).continuous.integrable_of_hasCompactSupport
      (prodBump_hasCompactSupport n r hr)
  have hball_meas : MeasurableSet (Metric.ball (0 : Model n) (r / 4)) :=
    Metric.isOpen_ball.measurableSet
  have hle : ∫ z in Metric.ball (0 : Model n) (r / 4), prodBump n r hr z ≤
      ∫ z : Model n, prodBump n r hr z :=
    setIntegral_le_integral hint (ae_of_all _ (prodBump_nonneg n r hr))
  have heq : ∫ z in Metric.ball (0 : Model n) (r / 4), prodBump n r hr z =
      ∫ _ in Metric.ball (0 : Model n) (r / 4), (1 : ℝ) := by
    refine setIntegral_congr_fun hball_meas fun z hz => ?_
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact prodBump_eq_one_of_norm_le n r hr (le_of_lt hz)
  have hpos_meas : 0 < (volume (Metric.ball (0 : Model n) (r / 4))).toReal := by
    have hne : volume (Metric.ball (0 : Model n) (r / 4)) ≠ 0 :=
      (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (by linarith))).ne'
    have htop : volume (Metric.ball (0 : Model n) (r / 4)) ≠ ⊤ :=
      measure_ball_lt_top.ne
    exact ENNReal.toReal_pos hne htop
  rw [heq, setIntegral_const, smul_eq_mul, mul_one] at hle
  exact lt_of_lt_of_le hpos_meas hle

def normBump (n : ℕ) (δ : ℝ) (hδ : 0 < δ) (z : Model n) : ℝ :=
  prodBump n δ hδ z / ∫ w : Model n, prodBump n δ hδ w

lemma normBump_contDiff (n : ℕ) (δ : ℝ) (hδ : 0 < δ) : ContDiff ℝ ∞ (normBump n δ hδ) :=
  (prodBump_contDiff n δ hδ).div_const _

lemma normBump_norm_lt_of_ne_zero (n : ℕ) (δ : ℝ) (hδ : 0 < δ) {z : Model n}
    (hz : normBump n δ hδ z ≠ 0) : ‖z‖ < δ := by
  by_contra hge
  push Not at hge
  apply hz
  unfold normBump
  rw [prodBump_eq_zero_of_norm_ge n δ hδ hge, zero_div]

lemma normBump_hasCompactSupport (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    HasCompactSupport (normBump n δ hδ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Model n) δ) ?_
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  exact le_of_lt (normBump_norm_lt_of_ne_zero n δ hδ hz)

lemma normBump_nonneg (n : ℕ) (δ : ℝ) (hδ : 0 < δ) (z : Model n) : 0 ≤ normBump n δ hδ z :=
  div_nonneg (prodBump_nonneg n δ hδ z) (le_of_lt (prodBump_integral_pos n δ hδ))

lemma normBump_integrable (n : ℕ) (δ : ℝ) (hδ : 0 < δ) : Integrable (normBump n δ hδ) volume :=
  (normBump_contDiff n δ hδ).continuous.integrable_of_hasCompactSupport (normBump_hasCompactSupport n δ hδ)

lemma normBump_integral_eq_one (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∫ z : Model n, normBump n δ hδ z = 1 := by
  unfold normBump
  rw [integral_div, div_self (prodBump_integral_pos n δ hδ).ne']

lemma mollify_chart {f : Y → ℝ} (hf : potential n f) (y₀ : Y) (c : Chart n Y)
    {x₀ : Model n} {r τ : ℝ} (hr : 0 < r) (hτ : 0 < τ)
    (hball : Metric.closedBall x₀ r ⊆ c.val.target)
    (hcomp : c.val.symm '' Metric.closedBall x₀ r ⊆ Comp n f y₀) :
    ∃ ρ_smooth : Model n → ℝ,
      ContDiff ℝ ∞ ρ_smooth ∧
      (∀ x ∈ Metric.closedBall x₀ (r / 2),
        |ρ_smooth x - chainDist n f y₀ (c.val.symm x)| ≤ τ) ∧
      (∀ x ∈ Metric.closedBall x₀ (r / 2), ∀ v : Model n,
        |fderiv ℝ ρ_smooth x v| ≤ 2 * Real.sqrt (metric (f ∘ c.val.symm) x v v)) := by
  have hB_comp : IsCompact (Metric.closedBall x₀ r) := isCompact_closedBall x₀ r
  have hρ_cont : ContinuousOn (fun z => chainDist n f y₀ (c.val.symm z)) (Metric.closedBall x₀ r) :=
    (continuousOn_chainDist hf y₀).comp (c.val.continuousOn_invFun.mono hball)
      (fun z hz => hcomp ⟨z, hz, rfl⟩)
  have hρ_uc : UniformContinuousOn (fun z => chainDist n f y₀ (c.val.symm z)) (Metric.closedBall x₀ r) :=
    hB_comp.uniformContinuousOn_of_continuous hρ_cont
  rw [Metric.uniformContinuousOn_iff] at hρ_uc
  obtain ⟨δ_uc, hδ_uc, hδ_uc_spec⟩ := hρ_uc τ hτ
  have hbm := metric_bounds_on_compact (hf.2 c).1 c.val.open_target
    (fun z hz => ((hf.2 c).2 z hz).1) hB_comp hball
  obtain ⟨δ_m1, hδ_m1, hδ_m1_spec⟩ := hbm.2 (1 / 3) (by norm_num)
  obtain ⟨δ_m2, hδ_m2, hδ_m2_spec⟩ := hbm.2 (5 / 4) (by norm_num)
  let δ := min (r / 4) (min δ_uc δ_m1)
  have hδ : 0 < δ := lt_min (by linarith) (lt_min hδ_uc hδ_m1)
  let η : Model n → ℝ := normBump n δ hδ
  have hη_cd : ContDiff ℝ ∞ η := normBump_contDiff n δ hδ
  have hη_cs : HasCompactSupport η := normBump_hasCompactSupport n δ hδ
  have hη_nonneg : ∀ z, 0 ≤ η z := normBump_nonneg n δ hδ
  have hη_int : Integrable η volume := normBump_integrable n δ hδ
  have hη_one : ∫ z, η z = 1 := normBump_integral_eq_one n δ hδ
  have hη_supp : ∀ z, η z ≠ 0 → ‖z‖ < δ := fun z hz => normBump_norm_lt_of_ne_zero n δ hδ hz
  let g : Model n → ℝ := (Metric.closedBall x₀ r).indicator (fun z => chainDist n f y₀ (c.val.symm z))
  have hg_int : Integrable g volume := by
    rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
    exact hρ_cont.integrableOn_compact hB_comp
  let ρ_smooth : Model n → ℝ := η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
  have hρs_cd : ContDiff ℝ ∞ ρ_smooth :=
    hη_cs.contDiff_convolution_left (L := ContinuousLinearMap.lsmul ℝ ℝ) (n := (⊤ : ℕ∞))
      hη_cd hg_int.locallyIntegrable
  have hbdd_g : ∃ C, ∀ z, ‖g z‖ ≤ C := by
    obtain ⟨C, hC⟩ := hB_comp.exists_bound_of_continuousOn hρ_cont
    refine ⟨max C 0, fun z => ?_⟩
    dsimp only [g]
    by_cases hz : z ∈ Metric.closedBall x₀ r
    · rw [Set.indicator_of_mem hz]; exact le_trans (hC z hz) (le_max_left _ _)
    · rw [Set.indicator_of_notMem hz, norm_zero]; exact le_max_right _ _
  obtain ⟨Cg, hCg⟩ := hbdd_g
  have hint_at : ∀ u : Model n, Integrable (fun y => η y * g (u - y)) volume := fun u => by
    have hmeas : AEStronglyMeasurable (fun y => η y * g (u - y)) volume :=
      hη_cd.continuous.aestronglyMeasurable.mul
        (hg_int.comp_sub_left u).aestronglyMeasurable
    refine (hη_int.norm.const_mul Cg).mono' hmeas (ae_of_all _ fun y => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hCg (u - y)) (norm_nonneg _)
  refine ⟨ρ_smooth, hρs_cd, ?_, ?_⟩
  · -- Part 1: |ρ_smooth x - ρ x| ≤ τ on closedBall x₀ (r/2)
    intro x hx
    have hxB : x ∈ Metric.closedBall x₀ r := Metric.closedBall_subset_closedBall (by linarith) hx
    have hgx : g x = chainDist n f y₀ (c.val.symm x) := Set.indicator_of_mem hxB _
    rw [← hgx]
    have hdiff_eq : ρ_smooth x - g x = ∫ y, η y * (g (x - y) - g x) := by
      have hconv : ρ_smooth x = ∫ y, η y * g (x - y) := by
        simp [ρ_smooth, MeasureTheory.convolution_def]
      rw [hconv]
      have hconst : g x = ∫ y, η y * g x := by
        rw [integral_mul_const, hη_one, one_mul]
      conv_lhs => rw [hconst]
      rw [← integral_sub (hint_at x) (hη_int.mul_const (g x))]
      congr 1; ext y; ring
    rw [hdiff_eq]
    calc |∫ y, η y * (g (x - y) - g x)|
        ≤ ∫ y, ‖η y * (g (x - y) - g x)‖ := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun y => η y * (g (x - y) - g x))
      _ ≤ ∫ y, η y * τ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            (hη_int.mul_const τ) (ae_of_all _ fun y => ?_)
          dsimp only
          rw [norm_mul, Real.norm_of_nonneg (hη_nonneg y), Real.norm_eq_abs]
          by_cases hη0 : η y = 0
          · simp [hη0]
          · have hy_lt : ‖y‖ < δ := hη_supp y hη0
            have hxy_B : x - y ∈ Metric.closedBall x₀ r := by
              rw [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
              have htri : ‖x - y - x₀‖ ≤ ‖x - x₀‖ + ‖y‖ := by
                have : x - y - x₀ = (x - x₀) - y := by abel
                rw [this]; exact norm_sub_le _ _
              have hy_r : ‖y‖ < r / 4 := lt_of_lt_of_le hy_lt (min_le_left _ _)
              linarith
            have hdist_uc : dist (x - y) x < δ_uc := by
              rw [dist_eq_norm]
              have : x - y - x = -y := by abel
              rw [this, norm_neg]
              exact lt_of_lt_of_le hy_lt ((min_le_right _ _).trans (min_le_left _ _))
            have hle_τ : |g (x - y) - g x| ≤ τ := by
              dsimp only [g]
              rw [Set.indicator_of_mem hxy_B, Set.indicator_of_mem hxB]
              have hlt := hδ_uc_spec (x - y) hxy_B x hxB hdist_uc
              rw [Real.dist_eq] at hlt
              exact le_of_lt hlt
            exact mul_le_mul_of_nonneg_left hle_τ (hη_nonneg y)
      _ = τ := by rw [integral_mul_const, hη_one, one_mul]
  · -- Part 2: |fderiv ℝ ρ_smooth x v| ≤ 2 * √(metric h x v v)
    intro x hx v
    have hdiff_t : ∀ t : ℝ, 0 < t → t < min (r / 4) δ_m2 / (‖v‖ + 1) →
        |ρ_smooth (x + t • v) - ρ_smooth x| ≤
          2 * t * Real.sqrt (metric (f ∘ c.val.symm) x v v) := by
      intro t ht ht_lt
      have htv_lt : t * ‖v‖ < min (r / 4) δ_m2 := by
        have hpos : 0 < ‖v‖ + 1 := by positivity
        have h1 : t * (‖v‖ + 1) < min (r / 4) δ_m2 := (lt_div_iff₀ hpos).mp ht_lt
        nlinarith [norm_nonneg v]
      have hdiff_eq : ρ_smooth (x + t • v) - ρ_smooth x =
          ∫ y, η y * (g (x + t • v - y) - g (x - y)) := by
        have h1 : ρ_smooth (x + t • v) = ∫ y, η y * g (x + t • v - y) := by
          simp [ρ_smooth, MeasureTheory.convolution_def]
        have h2 : ρ_smooth x = ∫ y, η y * g (x - y) := by
          simp [ρ_smooth, MeasureTheory.convolution_def]
        rw [h1, h2, ← integral_sub (hint_at (x + t • v)) (hint_at x)]
        congr 1; ext y; ring
      rw [hdiff_eq]
      calc |∫ y, η y * (g (x + t • v - y) - g (x - y))|
          ≤ ∫ y, ‖η y * (g (x + t • v - y) - g (x - y))‖ := by
              simpa only [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (fun y => η y * (g (x + t • v - y) - g (x - y)))
        _ ≤ ∫ y, η y * (2 * t * Real.sqrt (metric (f ∘ c.val.symm) x v v)) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
              (hη_int.mul_const _) (ae_of_all _ fun y => ?_)
            dsimp only
            rw [norm_mul, Real.norm_of_nonneg (hη_nonneg y), Real.norm_eq_abs]
            by_cases hη0 : η y = 0
            · simp [hη0]
            · have hy_lt : ‖y‖ < δ := hη_supp y hη0
              let z := x - y
              let w := x + t • v - y
              have hz_34 : z ∈ Metric.closedBall x₀ (3 * r / 4) := by
                rw [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
                have htri : ‖z - x₀‖ ≤ ‖x - x₀‖ + ‖y‖ := by
                  have : z - x₀ = (x - x₀) - y := by dsimp [z]; abel
                  rw [this]; exact norm_sub_le _ _
                have hy_r : ‖y‖ < r / 4 := lt_of_lt_of_le hy_lt (min_le_left _ _)
                linarith
              have hz_B : z ∈ Metric.closedBall x₀ r :=
                Metric.closedBall_subset_closedBall (by linarith) hz_34
              have hwz : w - z = t • v := by dsimp [z, w]; abel
              have hw_B : w ∈ Metric.closedBall x₀ r := by
                rw [Metric.mem_closedBall, dist_eq_norm] at hz_34 ⊢
                have htri : ‖w - x₀‖ ≤ ‖z - x₀‖ + ‖w - z‖ := by
                  have : w - x₀ = (z - x₀) + (w - z) := by abel
                  rw [this]; exact norm_add_le _ _
                rw [hwz, norm_smul, Real.norm_of_nonneg (le_of_lt ht)] at htri
                have : t * ‖v‖ < r / 4 := lt_of_lt_of_le htv_lt (min_le_left _ _)
                linarith
              have hstep_zw : Step n f (c.val.symm z) (c.val.symm w)
                  ((3 / 2 : ℝ) * Real.sqrt (metric (f ∘ c.val.symm) z (w - z) (w - z))) := by
                have hsegB : ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) • z + s • w ∈ Metric.closedBall x₀ r := by
                  intro s hs
                  exact (convex_closedBall x₀ r) hz_B hw_B (sub_nonneg.mpr hs.2) hs.1 (by ring)
                refine ⟨mul_nonneg (by norm_num) (Real.sqrt_nonneg _),
                  c, z, w, hball hz_B, hball hw_B, rfl, rfl,
                  fun s hs => hball (hsegB s hs), fun s hs => ?_⟩
                let u := (1 - s) • z + s • w
                have hu_mem : u ∈ c.val.target := hball (hsegB s hs)
                have huz_norm : ‖u - z‖ < δ_m2 := by
                  have : u - z = s • (w - z) := by dsimp [u]; module
                  rw [this, norm_smul, Real.norm_of_nonneg hs.1, hwz, norm_smul,
                    Real.norm_of_nonneg (le_of_lt ht)]
                  have h1 : s * (t * ‖v‖) ≤ t * ‖v‖ :=
                    mul_le_of_le_one_left (mul_nonneg (le_of_lt ht) (norm_nonneg v)) hs.2
                  exact lt_of_le_of_lt h1 (lt_of_lt_of_le htv_lt (min_le_right _ _))
                have hm := hδ_m2_spec z hz_B u hu_mem huz_norm (w - z)
                have h94 : (1 : ℝ) + 5 / 4 = (3 / 2) ^ 2 := by norm_num
                rw [h94] at hm
                have hsq := Real.sqrt_le_sqrt hm
                rwa [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)] at hsq
              have hreach_zw : Reachable n f (c.val.symm z) (c.val.symm w) :=
                ⟨_, Chain.single hstep_zw⟩
              have hcd_zw : chainDist n f (c.val.symm z) (c.val.symm w) ≤
                  (3 / 2 : ℝ) * Real.sqrt (metric (f ∘ c.val.symm) z (w - z) (w - z)) :=
                chainDist_le_of_chain (Chain.single hstep_zw)
              have hrz : Reachable n f y₀ (c.val.symm z) := hcomp ⟨z, hz_B, rfl⟩
              have hrw : Reachable n f y₀ (c.val.symm w) := hcomp ⟨w, hw_B, rfl⟩
              have htri1 := chainDist_triangle hrz hreach_zw
              have htri2 := chainDist_triangle hrw hreach_zw.symm
              rw [chainDist_comm f (c.val.symm w) (c.val.symm z)] at htri2
              have hdiff_gzw : |g w - g z| ≤
                  (3 / 2 : ℝ) * Real.sqrt (metric (f ∘ c.val.symm) z (w - z) (w - z)) := by
                dsimp only [g]
                rw [Set.indicator_of_mem hw_B, Set.indicator_of_mem hz_B, abs_le]
                exact ⟨by linarith, by linarith⟩
              have hzx_norm : ‖z - x‖ < δ_m1 := by
                have : z - x = -y := by dsimp [z]; abel
                rw [this, norm_neg]
                exact lt_of_lt_of_le hy_lt ((min_le_right _ _).trans (min_le_right _ _))
              have hxB : x ∈ Metric.closedBall x₀ r := Metric.closedBall_subset_closedBall (by linarith) hx
              have hmz_le : metric (f ∘ c.val.symm) z v v ≤
                  (4 / 3 : ℝ) * metric (f ∘ c.val.symm) x v v := by
                have := hδ_m1_spec x hxB z (hball hz_B) hzx_norm v
                linarith
              have hstep2 : (3 / 2 : ℝ) * Real.sqrt (metric (f ∘ c.val.symm) z (w - z) (w - z)) ≤
                  2 * t * Real.sqrt (metric (f ∘ c.val.symm) x v v) := by
                rw [hwz, metric_smul_both, Real.sqrt_mul (sq_nonneg t),
                  Real.sqrt_sq (le_of_lt ht)]
                have hsq1 : Real.sqrt (metric (f ∘ c.val.symm) z v v) ≤
                    Real.sqrt ((4 / 3 : ℝ) * metric (f ∘ c.val.symm) x v v) :=
                  Real.sqrt_le_sqrt hmz_le
                have hsq2 : Real.sqrt ((4 / 3 : ℝ) * metric (f ∘ c.val.symm) x v v) =
                    Real.sqrt (4 / 3 : ℝ) * Real.sqrt (metric (f ∘ c.val.symm) x v v) :=
                  Real.sqrt_mul (by norm_num) _
                have h32 : (3 / 2 : ℝ) * Real.sqrt (4 / 3 : ℝ) ≤ 2 := by
                  have hsq_le : ((3 / 2 : ℝ) * Real.sqrt (4 / 3 : ℝ)) ^ 2 ≤ 2 ^ 2 := by
                    rw [mul_pow, Real.sq_sqrt (by norm_num)]
                    norm_num
                  nlinarith [Real.sqrt_nonneg (4 / 3 : ℝ)]
                have hsq_nn : 0 ≤ Real.sqrt (metric (f ∘ c.val.symm) x v v) := Real.sqrt_nonneg _
                calc (3 / 2 : ℝ) * (t * Real.sqrt (metric (f ∘ c.val.symm) z v v))
                    ≤ (3 / 2 : ℝ) * (t * (Real.sqrt (4 / 3 : ℝ) * Real.sqrt (metric (f ∘ c.val.symm) x v v))) := by
                      rw [← hsq2]
                      exact mul_le_mul_of_nonneg_left
                        (mul_le_mul_of_nonneg_left hsq1 (le_of_lt ht)) (by norm_num)
                  _ = ((3 / 2 : ℝ) * Real.sqrt (4 / 3 : ℝ)) *
                        (t * Real.sqrt (metric (f ∘ c.val.symm) x v v)) := by ring
                  _ ≤ 2 * (t * Real.sqrt (metric (f ∘ c.val.symm) x v v)) :=
                      mul_le_mul_of_nonneg_right h32 (mul_nonneg (le_of_lt ht) hsq_nn)
                  _ = 2 * t * Real.sqrt (metric (f ∘ c.val.symm) x v v) := by ring
              exact mul_le_mul_of_nonneg_left (le_trans hdiff_gzw hstep2) (hη_nonneg y)
        _ = 2 * t * Real.sqrt (metric (f ∘ c.val.symm) x v v) := by
            rw [integral_mul_const, hη_one, one_mul]
    have hcurve : HasDerivAt (fun t : ℝ => ρ_smooth (x + t • v)) (fderiv ℝ ρ_smooth x v) 0 := by
      have h1 : HasFDerivAt ρ_smooth (fderiv ℝ ρ_smooth x) (x + (0 : ℝ) • v) := by
        simpa using (hρs_cd.differentiable (by simp) x).hasFDerivAt
      have h2 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add x
      exact h1.comp_hasDerivAt 0 h2
    have htend : Tendsto (fun t : ℝ => |t⁻¹ * (ρ_smooth (x + t • v) - ρ_smooth x)|)
        (𝓝[>] (0 : ℝ)) (𝓝 |fderiv ℝ ρ_smooth x v|) := by
      have hs := hcurve.tendsto_slope_zero_right
      simpa [slope_def_field, div_eq_inv_mul] using hs.abs
    have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        |t⁻¹ * (ρ_smooth (x + t • v) - ρ_smooth x)| ≤
          2 * Real.sqrt (metric (f ∘ c.val.symm) x v v) := by
      have hpos_eps : 0 < min (r / 4) δ_m2 / (‖v‖ + 1) :=
        div_pos (lt_min (by linarith) hδ_m2) (by positivity)
      filter_upwards [Ioo_mem_nhdsGT hpos_eps] with t ht
      rw [abs_mul, abs_inv, abs_of_pos ht.1]
      have hd := hdiff_t t ht.1 ht.2
      rw [inv_mul_le_iff₀ ht.1]
      linarith
    exact le_of_tendsto htend hev

/-! ### Section 5: Smooth cutoff on a single component -/

lemma chart_bump_smooth [IsManifold 𝓘(ℂ, Model n) ∞ Y]
    (c : Chart n Y) {x₀ : Model n} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall x₀ r ⊆ c.val.target) :
    let b : Y → ℝ := fun y => if y ∈ c.val.source then prodBump n (r / 2) (by linarith) (c.val y - x₀) else 0
    (∀ d : Chart n Y, ContDiffOn ℝ ∞ (b ∘ d.val.symm) d.val.target) ∧
    (∀ y, 0 ≤ b y) ∧
    (∀ y ∈ c.val.symm '' Metric.ball x₀ (r / 8), b y = 1) ∧
    (∀ y, b y ≠ 0 → y ∈ c.val.symm '' Metric.closedBall x₀ (r / 2)) := by
  intro b
  have hK_comp : IsCompact (c.val.symm '' Metric.closedBall x₀ (r / 2)) :=
    (isCompact_closedBall x₀ (r / 2)).image_of_continuousOn
      (c.val.continuousOn_invFun.mono ((Metric.closedBall_subset_closedBall (by linarith)).trans hball))
  have hsupp : ∀ y, b y ≠ 0 → y ∈ c.val.symm '' Metric.closedBall x₀ (r / 2) := by
    intro y hy
    by_cases hys : y ∈ c.val.source
    · dsimp [b] at hy
      rw [if_pos hys] at hy
      have hlt : ‖c.val y - x₀‖ < r / 2 := by
        by_contra hge
        push Not at hge
        exact hy (prodBump_eq_zero_of_norm_ge n (r / 2) (by linarith) hge)
      exact ⟨c.val y, by rw [Metric.mem_closedBall, dist_eq_norm]; exact le_of_lt hlt,
        c.val.left_inv hys⟩
    · dsimp [b] at hy; rw [if_neg hys] at hy; exact False.elim (hy rfl)
  refine ⟨fun d => ?_, fun y => ?_, fun y hy => ?_, hsupp⟩
  · intro x hx
    by_cases hyK : d.val.symm x ∈ c.val.symm '' Metric.closedBall x₀ (r / 2)
    · rcases hyK with ⟨z, hz, hzy⟩
      have hxs : d.val.symm x ∈ c.val.source := by
        rw [← hzy]
        exact c.val.map_target (hball (Metric.closedBall_subset_closedBall (by linarith) hz))
      have hT_mem : d.val.symm.trans c.val ∈ contDiffGroupoid ∞ 𝓘(ℂ, Model n) :=
        StructureGroupoid.compatible (contDiffGroupoid ∞ 𝓘(ℂ, Model n)) d.property c.property
      have hT_cd : ContDiffOn ℝ ∞ (c.val ∘ d.val.symm) (d.val.symm.trans c.val).source := by
        have := hT_mem.1
        simpa [contDiffPregroupoid] using this.restrict_scalars ℝ
      have hopen := (d.val.symm.trans c.val).open_source
      have hx_src : x ∈ (d.val.symm.trans c.val).source := ⟨hx, hxs⟩
      have hT_at : ContDiffAt ℝ ∞ (c.val ∘ d.val.symm) x := hT_cd.contDiffAt (hopen.mem_nhds hx_src)
      have hcomp_cd : ContDiffAt ℝ ∞
          (fun w => prodBump n (r / 2) (by linarith) (c.val (d.val.symm w) - x₀)) x :=
        (prodBump_contDiff n (r / 2) (by linarith)).contDiffAt.comp x
          (hT_at.sub contDiffAt_const)
      have heq : b ∘ d.val.symm =ᶠ[𝓝 x]
          (fun w => prodBump n (r / 2) (by linarith) (c.val (d.val.symm w) - x₀)) := by
        filter_upwards [hopen.mem_nhds hx_src] with w hw
        have hw2 : d.val.symm w ∈ c.val.source := hw.2
        simp only [Function.comp_apply, b, if_pos hw2]
      exact (hcomp_cd.congr_of_eventuallyEq heq).contDiffWithinAt
    · have hopen_compl : IsOpen (c.val.symm '' Metric.closedBall x₀ (r / 2))ᶜ :=
        hK_comp.isClosed.isOpen_compl
      have hcont : ContinuousAt d.val.symm x := d.val.symm.continuousAt hx
      have hnhds : d.val.symm ⁻¹' (c.val.symm '' Metric.closedBall x₀ (r / 2))ᶜ ∈ 𝓝 x :=
        hcont.preimage_mem_nhds (hopen_compl.mem_nhds hyK)
      have heq : b ∘ d.val.symm =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [hnhds] with w hw
        by_contra hne
        exact hw (hsupp (d.val.symm w) hne)
      exact (contDiffAt_const.congr_of_eventuallyEq heq).contDiffWithinAt
  · dsimp [b]; split_ifs
    · exact prodBump_nonneg n (r / 2) (by linarith) _
    · exact le_rfl
  · rcases hy with ⟨z, hz, rfl⟩
    have hz_tgt : z ∈ c.val.target :=
      hball (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hz))
    have hsrc : c.val.symm z ∈ c.val.source := c.val.map_target hz_tgt
    dsimp [b]
    rw [if_pos hsrc, c.val.right_inv hz_tgt]
    apply prodBump_eq_one_of_norm_le
    rw [Metric.mem_ball, dist_eq_norm] at hz
    linarith

lemma cutoff_on_comp [CompleteSpace Y] [IsManifold 𝓘(ℂ, Model n) ∞ Y]
    {f : Y → ℝ} (hf : potential n f) (y₀ : Y)
    {K : Set Y} (hK : IsCompact K) (hK_sub : K ⊆ Comp n f y₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ χ : Y → ℝ,
      HasCompactSupport χ ∧
      (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧
      (∀ y ∈ K, χ y = 1) ∧
      (∀ y, y ∉ Comp n f y₀ → χ y = 0) ∧
      (∀ c : Chart n Y, ContDiffOn ℝ ∞ (χ ∘ c.val.symm) c.val.target) ∧
      (∀ c : Chart n Y, ∀ x ∈ c.val.target, ∀ v : Model n,
        |fderiv ℝ (χ ∘ c.val.symm) x v| ≤ ε * Real.sqrt (metric (f ∘ c.val.symm) x v v)) := by
  -- Bound chainDist on compact K
  have hM_exists : ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ K, chainDist n f y₀ y ≤ M := by
    by_cases hKne : K.Nonempty
    · obtain ⟨y, hyK, hymax⟩ := hK.exists_isMaxOn hKne ((continuousOn_chainDist hf y₀).mono hK_sub)
      exact ⟨chainDist n f y₀ y, chainDist_nonneg f y₀ y,
        fun z hz => isMaxOn_iff.mp hymax z hz⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      subst hKne; exact ⟨0, le_rfl, fun _ h => False.elim h⟩
  obtain ⟨M, hM0, hM_spec⟩ := hM_exists
  -- Fixed 1D cutoff φ₀ : ℝ → ℝ (1 on [-1, 1], 0 outside (-2, 2))
  let φ₀ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, by norm_num⟩
  have hφ₀_deriv_cont : Continuous (deriv φ₀) :=
    (φ₀.contDiff : ContDiff ℝ ∞ φ₀).continuous_deriv (by simp)
  obtain ⟨L₀, hL₀⟩ := (isCompact_closedBall (0 : ℝ) 2).exists_bound_of_continuousOn
    hφ₀_deriv_cont.continuousOn
  set L := max L₀ 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hφ₀_deriv_le : ∀ t : ℝ, |deriv φ₀ t| ≤ L := by
    intro t
    by_cases ht : |t| ≤ 2
    · have hmem : t ∈ Metric.closedBall (0 : ℝ) 2 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using ht
      exact le_trans (by simpa [Real.norm_eq_abs] using hL₀ t hmem) (le_max_left _ _)
    · push Not at ht
      have hev : (φ₀ : ℝ → ℝ) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht] with s hs
        apply φ₀.zero_of_le_dist
        simpa [φ₀, Real.dist_eq] using le_of_lt hs
      rw [hev.deriv_eq, deriv_const, abs_zero]
      exact le_of_lt hL_pos
  -- Choose R large enough
  set R := max (M + 2) (3 * L / ε + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hR_M : M + 2 ≤ R := le_max_left _ _
  have hR_eps : 3 * L / R ≤ ε := by
    have h1 : 3 * L / ε < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    rw [div_le_iff₀ hR_pos]
    have h2 := (div_lt_iff₀ hε).mp h1
    linarith
  -- Compact ball C = {q ∈ Comp y₀ | chainDist y₀ q ≤ 3*R}
  set C := {q ∈ Comp n f y₀ | chainDist n f y₀ q ≤ 3 * R}
  set U := {q ∈ Comp n f y₀ | chainDist n f y₀ q < 3 * R}
  have hC_comp : IsCompact C := isCompact_closedChainBall hf y₀ (3 * R)
  have hU_open : IsOpen U := by
    have h1 := (continuousOn_chainDist hf y₀).isOpen_inter_preimage
      (isOpen_comp hf y₀) (isOpen_Iio (a := 3 * R))
    simpa [U, Set.inter_def] using h1
  -- Cover C by finitely many chart balls whose closed balls stay in Comp y₀
  have hcov_pt : ∀ p ∈ C, ∃ (c : Chart n Y) (r : ℝ), 0 < r ∧
      p ∈ c.val.source ∧ Metric.closedBall (c.val p) r ⊆ c.val.target ∧
      c.val.symm '' Metric.closedBall (c.val p) r ⊆ Comp n f y₀ := by
    intro p hp
    let c : Chart n Y := ⟨chartAt (Model n) p, chart_mem_atlas (Model n) p⟩
    have hp_src : p ∈ c.val.source := mem_chart_source (Model n) p
    have hxp : c.val p ∈ c.val.target := c.val.map_source hp_src
    have hopen_int : IsOpen (c.val.target ∩ c.val.symm ⁻¹' Comp n f y₀) := by
      have hpre := c.val.continuousOn_invFun.isOpen_inter_preimage c.val.open_target
        (isOpen_comp hf y₀)
      exact hpre
    have hxp_int : c.val p ∈ c.val.target ∩ c.val.symm ⁻¹' Comp n f y₀ :=
      ⟨hxp, by simpa [c.val.left_inv hp_src] using hp.1⟩
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hopen_int (c.val p) hxp_int
    refine ⟨c, δ / 2, half_pos hδ, hp_src, ?_, ?_⟩
    · intro z hz
      exact (hsub (Metric.closedBall_subset_ball (by linarith) hz)).1
    · rintro q ⟨z, hz, rfl⟩
      exact (hsub (Metric.closedBall_subset_ball (by linarith) hz)).2
  choose ch rad hrad_pos hp_src hball_tgt hball_comp using fun p : C => hcov_pt p.1 p.2
  set V : C → Set Y := fun p => (ch p).val.symm '' Metric.ball ((ch p).val p.1) (rad p / 8)
  have hV_open : ∀ p : C, IsOpen (V p) := by
    intro p
    have hsub : Metric.ball ((ch p).val p.1) (rad p / 8) ⊆ (ch p).val.target :=
      (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith [hrad_pos p]))).trans (hball_tgt p)
    exact (ch p).val.isOpen_image_symm_of_subset_target Metric.isOpen_ball hsub
  have hC_cov : C ⊆ ⋃ p : C, V p := by
    intro p hp
    refine Set.mem_iUnion.mpr ⟨⟨p, hp⟩, (ch ⟨p, hp⟩).val p,
      Metric.mem_ball_self (by linarith [hrad_pos ⟨p, hp⟩]), (ch ⟨p, hp⟩).val.left_inv (hp_src ⟨p, hp⟩)⟩
  obtain ⟨F, hF_cov⟩ := hC_comp.elim_finite_subcover V hV_open hC_cov
  -- Build bump functions b_p and partition of unity ψ_p on an open neighborhood W of C
  set b : C → Y → ℝ := fun p y =>
    if y ∈ (ch p).val.source then
      prodBump n (rad p / 2) (by linarith [hrad_pos p]) ((ch p).val y - (ch p).val p.1)
    else 0
  have hb_props : ∀ p : C,
      (∀ d : Chart n Y, ContDiffOn ℝ ∞ (b p ∘ d.val.symm) d.val.target) ∧
      (∀ y, 0 ≤ b p y) ∧
      (∀ y ∈ V p, b p y = 1) ∧
      (∀ y, b p y ≠ 0 → y ∈ (ch p).val.symm '' Metric.closedBall ((ch p).val p.1) (rad p / 2)) :=
    fun p => chart_bump_smooth (ch p) (hrad_pos p) (hball_tgt p)
  set S : Y → ℝ := fun y => ∑ p ∈ F, b p y
  have hS_pos_C : ∀ y ∈ C, 0 < S y := by
    intro y hy
    have hmem := hF_cov hy
    simp only [Set.mem_iUnion, exists_prop] at hmem
    rcases hmem with ⟨p, hpF, hyV⟩
    have hbp : b p y = 1 := (hb_props p).2.2.1 y hyV
    have hle : b p y ≤ S y := Finset.single_le_sum (fun q _ => (hb_props q).2.1 y) hpF
    linarith
  have hS_cd : ∀ d : Chart n Y, ContDiffOn ℝ ∞ (S ∘ d.val.symm) d.val.target := by
    intro d
    have heq : S ∘ d.val.symm = fun x => ∑ p ∈ F, (b p ∘ d.val.symm) x := by ext x; simp [S]
    rw [heq]
    exact ContDiffOn.sum fun p _ => (hb_props p).1 d
  set ψ : C → Y → ℝ := fun p y => b p y / S y
  have hψ_nonneg : ∀ p y, y ∈ C → 0 ≤ ψ p y := fun p y hy =>
    div_nonneg ((hb_props p).2.1 y) (le_of_lt (hS_pos_C y hy))
  have hψ_sum : ∀ y ∈ C, ∑ p ∈ F, ψ p y = 1 := by
    intro y hy
    dsimp [ψ]
    rw [← Finset.sum_div, div_self (hS_pos_C y hy).ne']
  -- Bound |dψ_p|_g on each compact support piece K_p = closedBall (ch p p) (rad p / 2)
  have hψ_grad_bound : ∀ p ∈ F, ∃ B_p : ℝ, 0 ≤ B_p ∧
      ∀ x ∈ Metric.closedBall ((ch p).val p.1) (rad p / 2),
        (ch p).val.symm x ∈ U →
        ∀ v : Model n,
          |fderiv ℝ (ψ p ∘ (ch p).val.symm) x v| ≤
            B_p * Real.sqrt (metric (f ∘ (ch p).val.symm) x v v) := by
    intro p _
    set K_p := Metric.closedBall ((ch p).val p.1) (rad p / 2)
    have hKp_comp : IsCompact K_p := isCompact_closedBall _ _
    have hKp_sub : K_p ⊆ (ch p).val.target :=
      (Metric.closedBall_subset_closedBall (by linarith [hrad_pos p])).trans (hball_tgt p)
    have hbm := metric_bounds_on_compact (hf.2 (ch p)).1 (ch p).val.open_target
      (fun z hz => ((hf.2 (ch p)).2 z hz).1) hKp_comp hKp_sub
    obtain ⟨c₁, _, hc1_pos, _, hc1_spec⟩ := hbm.1
    -- Bound ‖fderiv ℝ (ψ p ∘ c⁻¹) x‖ on K_p ∩ (c⁻¹ ⁻¹' C)
    set K_pC := K_p ∩ (ch p).val.symm ⁻¹' C
    have hKpC_comp : IsCompact K_pC := by
      have hcl : IsClosed K_pC :=
        ((ch p).val.continuousOn_invFun.mono hKp_sub).preimage_isClosed_of_isClosed
          Metric.isClosed_closedBall (isClosed_closedChainBall hf y₀ (3 * R))
      exact hKp_comp.of_isClosed_subset hcl Set.inter_subset_left
    have hψ_cd_on : ∀ x ∈ K_pC, ContDiffAt ℝ ∞ (ψ p ∘ (ch p).val.symm) x := by
      intro x hx
      have hxt : x ∈ (ch p).val.target := hKp_sub hx.1
      have hS_pos : 0 < (S ∘ (ch p).val.symm) x := hS_pos_C _ hx.2
      have hb_at : ContDiffAt ℝ ∞ (b p ∘ (ch p).val.symm) x :=
        ((hb_props p).1 (ch p)).contDiffAt ((ch p).val.open_target.mem_nhds hxt)
      have hS_at : ContDiffAt ℝ ∞ (S ∘ (ch p).val.symm) x :=
        (hS_cd (ch p)).contDiffAt ((ch p).val.open_target.mem_nhds hxt)
      exact hb_at.div hS_at hS_pos.ne'
    have hderiv_cont : ContinuousOn (fun x => ‖fderiv ℝ (ψ p ∘ (ch p).val.symm) x‖) K_pC := by
      intro x hx
      have hcd := hψ_cd_on x hx
      have hf' : ContDiffAt ℝ ∞ (fderiv ℝ (ψ p ∘ (ch p).val.symm)) x := by
        simpa using hcd.fderiv_right (m := ∞) (by simp)
      exact hf'.continuousAt.norm.continuousWithinAt
    obtain ⟨D_p, hD_p⟩ := hKpC_comp.exists_bound_of_continuousOn hderiv_cont
    refine ⟨max D_p 0 / Real.sqrt c₁, div_nonneg (le_max_right _ _) (Real.sqrt_nonneg _),
      fun x hx hxU v => ?_⟩
    have hxC : (ch p).val.symm x ∈ C := ⟨hxU.1, le_of_lt hxU.2⟩
    have hnorm_le : ‖fderiv ℝ (ψ p ∘ (ch p).val.symm) x‖ ≤ max D_p 0 := by
      have h1 := hD_p x ⟨hx, hxC⟩
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
      exact le_trans h1 (le_max_left _ _)
    have hval_le : |fderiv ℝ (ψ p ∘ (ch p).val.symm) x v| ≤ max D_p 0 * ‖v‖ := by
      calc |fderiv ℝ (ψ p ∘ (ch p).val.symm) x v|
          = ‖fderiv ℝ (ψ p ∘ (ch p).val.symm) x v‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ (ψ p ∘ (ch p).val.symm) x‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
        _ ≤ max D_p 0 * ‖v‖ := mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg v)
    have hmet_lo : Real.sqrt c₁ * ‖v‖ ≤ Real.sqrt (metric (f ∘ (ch p).val.symm) x v v) := by
      calc Real.sqrt c₁ * ‖v‖ = Real.sqrt (c₁ * ‖v‖ ^ 2) := by
            rw [Real.sqrt_mul (le_of_lt hc1_pos), Real.sqrt_sq (norm_nonneg v)]
        _ ≤ Real.sqrt (metric (f ∘ (ch p).val.symm) x v v) :=
            Real.sqrt_le_sqrt (hc1_spec x hx v).1
    have hsq_pos : 0 < Real.sqrt c₁ := Real.sqrt_pos.mpr hc1_pos
    calc |fderiv ℝ (ψ p ∘ (ch p).val.symm) x v|
        ≤ max D_p 0 * ‖v‖ := hval_le
      _ = (max D_p 0 / Real.sqrt c₁) * (Real.sqrt c₁ * ‖v‖) := by field_simp
      _ ≤ (max D_p 0 / Real.sqrt c₁) * Real.sqrt (metric (f ∘ (ch p).val.symm) x v v) :=
          mul_le_mul_of_nonneg_left hmet_lo (div_nonneg (le_max_right _ _) (le_of_lt hsq_pos))
  choose B_p hBp_nn hBp_spec using fun p : F => hψ_grad_bound p.1 p.2
  set B_sum : ℝ := ∑ p : F, B_p p
  have hBsum_nn : 0 ≤ B_sum := Finset.sum_nonneg fun p _ => hBp_nn p
  set τ : ℝ := min (1 / 4) (1 / (B_sum + 1))
  have hτ_pos : 0 < τ := lt_min (by norm_num) (div_pos zero_lt_one (by linarith))
  -- Mollify chainDist in each chart p ∈ F with accuracy τ
  choose ρ_loc hρ_cd hρ_close hρ_grad using fun p : F =>
    mollify_chart hf y₀ (ch p.1) (hrad_pos p.1) hτ_pos (hball_tgt p.1) (hball_comp p.1)
  -- Glue into ρ_tilde on Y
  set term : F → Y → ℝ := fun p y =>
    if y ∈ (ch p.1).val.source then ψ p.1 y * ρ_loc p ((ch p.1).val y) else 0
  set ρ_tilde : Y → ℝ := fun y => ∑ p : F, term p y
  -- Smoothness and derivative of each term on U in ANY chart d
  have hterm_cd : ∀ (p : F) (d : Chart n Y) (x : Model n),
      x ∈ d.val.target → d.val.symm x ∈ U →
      ContDiffAt ℝ ∞ (term p ∘ d.val.symm) x := by
    intro p d x hx hxU
    have hxC : d.val.symm x ∈ C := ⟨hxU.1, le_of_lt hxU.2⟩
    have hK_comp : IsCompact ((ch p.1).val.symm '' Metric.closedBall ((ch p.1).val p.1.1) (rad p.1 / 2)) :=
      (isCompact_closedBall _ _).image_of_continuousOn
        ((ch p.1).val.continuousOn_invFun.mono
          ((Metric.closedBall_subset_closedBall (by linarith [hrad_pos p.1])).trans (hball_tgt p.1)))
    by_cases hyK : d.val.symm x ∈ (ch p.1).val.symm '' Metric.closedBall ((ch p.1).val p.1.1) (rad p.1 / 2)
    · rcases hyK with ⟨z, hz, hzy⟩
      have hxs : d.val.symm x ∈ (ch p.1).val.source := by
        rw [← hzy]
        exact (ch p.1).val.map_target
          (hball_tgt p.1 (Metric.closedBall_subset_closedBall (by linarith [hrad_pos p.1]) hz))
      have hT_mem : d.val.symm.trans (ch p.1).val ∈ contDiffGroupoid ∞ 𝓘(ℂ, Model n) :=
        StructureGroupoid.compatible (contDiffGroupoid ∞ 𝓘(ℂ, Model n)) d.property (ch p.1).property
      have hT_cd : ContDiffOn ℝ ∞ ((ch p.1).val ∘ d.val.symm) (d.val.symm.trans (ch p.1).val).source := by
        simpa [contDiffPregroupoid] using hT_mem.1.restrict_scalars ℝ
      have hopen := (d.val.symm.trans (ch p.1).val).open_source
      have hx_src : x ∈ (d.val.symm.trans (ch p.1).val).source := ⟨hx, hxs⟩
      have hT_at : ContDiffAt ℝ ∞ ((ch p.1).val ∘ d.val.symm) x := hT_cd.contDiffAt (hopen.mem_nhds hx_src)
      have hb_at : ContDiffAt ℝ ∞ (b p.1 ∘ d.val.symm) x :=
        ((hb_props p.1).1 d).contDiffAt (d.val.open_target.mem_nhds hx)
      have hS_at : ContDiffAt ℝ ∞ (S ∘ d.val.symm) x :=
        (hS_cd d).contDiffAt (d.val.open_target.mem_nhds hx)
      have hψ_at : ContDiffAt ℝ ∞ (ψ p.1 ∘ d.val.symm) x :=
        hb_at.div hS_at (hS_pos_C _ hxC).ne'
      have hρ_at : ContDiffAt ℝ ∞ (fun w => ρ_loc p ((ch p.1).val (d.val.symm w))) x :=
        (hρ_cd p).contDiffAt.comp x hT_at
      have heq : term p ∘ d.val.symm =ᶠ[𝓝 x]
          fun w => (ψ p.1 ∘ d.val.symm) w * ρ_loc p ((ch p.1).val (d.val.symm w)) := by
        filter_upwards [hopen.mem_nhds hx_src] with w hw
        have hw2 : d.val.symm w ∈ (ch p.1).val.source := hw.2
        simp only [Function.comp_apply, term, if_pos hw2]
      exact (hψ_at.mul hρ_at).congr_of_eventuallyEq heq
    · have hopen_compl : IsOpen ((ch p.1).val.symm '' Metric.closedBall ((ch p.1).val p.1.1) (rad p.1 / 2))ᶜ :=
        hK_comp.isClosed.isOpen_compl
      have hnhds : d.val.symm ⁻¹' ((ch p.1).val.symm '' Metric.closedBall ((ch p.1).val p.1.1) (rad p.1 / 2))ᶜ ∈ 𝓝 x :=
        (d.val.symm.continuousAt hx).preimage_mem_nhds (hopen_compl.mem_nhds hyK)
      have heq : term p ∘ d.val.symm =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [hnhds] with w hw
        simp only [Function.comp_apply, term]
        split_ifs with hws
        · have hb0 : b p.1 (d.val.symm w) = 0 := by
            by_contra hne; exact hw ((hb_props p.1).2.2.2 _ hne)
          simp [ψ, hb0]
        · rfl
      exact contDiffAt_const.congr_of_eventuallyEq heq
  -- Approximation |ρ_tilde y - chainDist y₀ y| ≤ 1/4 on U
  have hρt_close : ∀ y ∈ U, |ρ_tilde y - chainDist n f y₀ y| ≤ 1 / 4 := by
    intro y hy
    have hyC : y ∈ C := ⟨hy.1, le_of_lt hy.2⟩
    have hsum1 : ∑ p : F, ψ p.1 y = 1 := by
      rw [Finset.sum_coe_sort F (fun q => ψ q y)]
      exact hψ_sum y hyC
    have hterm_eq : ∀ p : F, term p y - ψ p.1 y * chainDist n f y₀ y =
        if y ∈ (ch p.1).val.source then ψ p.1 y * (ρ_loc p ((ch p.1).val y) - chainDist n f y₀ y) else 0 := by
      intro p
      dsimp [term]
      split_ifs with hys
      · ring
      · have hb0 : b p.1 y = 0 := by
          dsimp [b]; rw [if_neg hys]
        simp [ψ, hb0]
    have hdiff : ρ_tilde y - chainDist n f y₀ y =
        ∑ p : F, (term p y - ψ p.1 y * chainDist n f y₀ y) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul]
    rw [hdiff]
    calc |∑ p : F, (term p y - ψ p.1 y * chainDist n f y₀ y)|
        ≤ ∑ p : F, |term p y - ψ p.1 y * chainDist n f y₀ y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p : F, ψ p.1 y * τ := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [hterm_eq p]
          split_ifs with hys
          · by_cases hb0 : b p.1 y = 0
            · simp [ψ, hb0]
            · have hyK := (hb_props p.1).2.2.2 y hb0
              rcases hyK with ⟨z, hz, hzy⟩
              have hcy : (ch p.1).val y = z := by
                rw [← hzy, (ch p.1).val.right_inv
                  (hball_tgt p.1 (Metric.closedBall_subset_closedBall (by linarith [hrad_pos p.1]) hz))]
              have hcl := hρ_close p z hz
              rw [hzy] at hcl
              rw [hcy, abs_mul, abs_of_nonneg (hψ_nonneg p.1 y hyC)]
              exact mul_le_mul_of_nonneg_left hcl (hψ_nonneg p.1 y hyC)
          · simp only [abs_zero]
            exact mul_nonneg (hψ_nonneg p.1 y hyC) (le_of_lt hτ_pos)
      _ = τ := by rw [← Finset.sum_mul, hsum1, one_mul]
      _ ≤ 1 / 4 := min_le_left _ _
  -- Gradient bound |fderiv ℝ (ρ_tilde ∘ d⁻¹) x v| ≤ 3 * √(metric (f ∘ d⁻¹) x v v) on U
  have hρt_grad : ∀ (d : Chart n Y) (x : Model n), x ∈ d.val.target → d.val.symm x ∈ U →
      ∀ v : Model n, |fderiv ℝ (ρ_tilde ∘ d.val.symm) x v| ≤
        3 * Real.sqrt (metric (f ∘ d.val.symm) x v v) := by
    intro d x hx hxU v
    have hxC : d.val.symm x ∈ C := ⟨hxU.1, le_of_lt hxU.2⟩
    set ρ0 := chainDist n f y₀ (d.val.symm x)
    -- ∑_p fderiv (ψ_p ∘ d⁻¹) x = 0 since ∑_p ψ_p = 1 on open U
    have hψ_at_d : ∀ p : F, ContDiffAt ℝ ∞ (ψ p.1 ∘ d.val.symm) x := fun p => by
      have hb_at : ContDiffAt ℝ ∞ (b p.1 ∘ d.val.symm) x :=
        ((hb_props p.1).1 d).contDiffAt (d.val.open_target.mem_nhds hx)
      have hS_at : ContDiffAt ℝ ∞ (S ∘ d.val.symm) x :=
        (hS_cd d).contDiffAt (d.val.open_target.mem_nhds hx)
      exact hb_at.div hS_at (hS_pos_C _ hxC).ne'
    have hsum_ψ_deriv : ∑ p : F, fderiv ℝ (ψ p.1 ∘ d.val.symm) x v = 0 := by
      have hnhds : d.val.symm ⁻¹' U ∈ 𝓝 x :=
        (d.val.symm.continuousAt hx).preimage_mem_nhds (hU_open.mem_nhds hxU)
      have heq : (fun w => ∑ p : F, (ψ p.1 ∘ d.val.symm) w) =ᶠ[𝓝 x] Function.const (Model n) (1 : ℝ) := by
        filter_upwards [hnhds] with w hw
        have hwC : d.val.symm w ∈ C := ⟨hw.1, le_of_lt hw.2⟩
        change ∑ p : F, ψ p.1 (d.val.symm w) = 1
        rw [Finset.sum_coe_sort F (fun q => ψ q (d.val.symm w))]
        exact hψ_sum (d.val.symm w) hwC
      have hfd := heq.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_const, fderiv_fun_sum (fun p _ => (hψ_at_d p).differentiableAt (by simp))] at hfd
      have := congrArg (fun L : Model n →L[ℝ] ℝ => L v) hfd
      simpa using this
    -- Decompose fderiv (ρ_tilde ∘ d⁻¹) x v
    have hsum_term_fd : fderiv ℝ (ρ_tilde ∘ d.val.symm) x v =
        ∑ p : F, fderiv ℝ (term p ∘ d.val.symm) x v := by
      have heq : ρ_tilde ∘ d.val.symm = fun w => ∑ p : F, (term p ∘ d.val.symm) w := by
        ext w; simp [ρ_tilde]
      rw [heq, fderiv_fun_sum (fun p _ => (hterm_cd p d x hx hxU).differentiableAt (by simp))]
      simp
    have hterm_bound : ∀ p : F,
        |fderiv ℝ (term p ∘ d.val.symm) x v - ρ0 * fderiv ℝ (ψ p.1 ∘ d.val.symm) x v| ≤
          (2 * ψ p.1 (d.val.symm x) + τ * B_p p) *
            Real.sqrt (metric (f ∘ d.val.symm) x v v) := by
      intro p
      have hK_comp : IsCompact ((ch p.1).val.symm '' Metric.closedBall ((ch p.1).val p.1.1) (rad p.1 / 2)) :=
        (isCompact_closedBall _ _).image_of_continuousOn
          ((ch p.1).val.continuousOn_invFun.mono
            ((Metric.closedBall_subset_closedBall (by linarith [hrad_pos p.1])).trans (hball_tgt p.1)))
      by_cases hyK : d.val.symm x ∈ (ch p.1).val.symm '' Metric.closedBall ((ch p.1).val p.1.1) (rad p.1 / 2)
      · rcases hyK with ⟨z, hz, hzy⟩
        have hxs : d.val.symm x ∈ (ch p.1).val.source := by
          rw [← hzy]
          exact (ch p.1).val.map_target
            (hball_tgt p.1 (Metric.closedBall_subset_closedBall (by linarith [hrad_pos p.1]) hz))
        have hT_mem : d.val.symm.trans (ch p.1).val ∈ contDiffGroupoid ∞ 𝓘(ℂ, Model n) :=
          StructureGroupoid.compatible (contDiffGroupoid ∞ 𝓘(ℂ, Model n)) d.property (ch p.1).property
        have hT_cd : ContDiffOn ℝ ∞ ((ch p.1).val ∘ d.val.symm) (d.val.symm.trans (ch p.1).val).source := by
          simpa [contDiffPregroupoid] using hT_mem.1.restrict_scalars ℝ
        have hopen := (d.val.symm.trans (ch p.1).val).open_source
        have hx_src : x ∈ (d.val.symm.trans (ch p.1).val).source := ⟨hx, hxs⟩
        set T := (ch p.1).val ∘ d.val.symm
        have hT_at : ContDiffAt ℝ ∞ T x := hT_cd.contDiffAt (hopen.mem_nhds hx_src)
        have hTx : T x = z := by
          dsimp [T]; rw [← hzy, (ch p.1).val.right_inv
            (hball_tgt p.1 (Metric.closedBall_subset_closedBall (by linarith [hrad_pos p.1]) hz))]
        have hheq : term p ∘ d.val.symm =ᶠ[𝓝 x]
            fun w => (ψ p.1 ∘ d.val.symm) w * (ρ_loc p ∘ T) w := by
          filter_upwards [hopen.mem_nhds hx_src] with w hw
          have hw2 : d.val.symm w ∈ (ch p.1).val.source := hw.2
          simp only [Function.comp_apply, term, T, if_pos hw2]
        have hρT_diff : DifferentiableAt ℝ (ρ_loc p ∘ T) x :=
          ((hρ_cd p).differentiable (by simp) (T x)).comp x (hT_at.differentiableAt (by simp))
        have hprod : fderiv ℝ (term p ∘ d.val.symm) x v =
            ψ p.1 (d.val.symm x) * fderiv ℝ (ρ_loc p ∘ T) x v +
            ρ_loc p (T x) * fderiv ℝ (ψ p.1 ∘ d.val.symm) x v := by
          rw [hheq.fderiv_eq (𝕜 := ℝ)]
          have hmul := ((hψ_at_d p).differentiableAt (by simp)).hasFDerivAt.mul hρT_diff.hasFDerivAt
          change fderiv ℝ ((ψ p.1 ∘ d.val.symm) * (ρ_loc p ∘ T)) x v = _
          rw [hmul.fderiv]
          simp [mul_comm]
        have hchain_ρ : fderiv ℝ (ρ_loc p ∘ T) x v = fderiv ℝ (ρ_loc p) (T x) (fderiv ℝ T x v) := by
          rw [fderiv_comp x ((hρ_cd p).differentiable (by simp) (T x)) (hT_at.differentiableAt (by simp))]
          rfl
        have hchain_ψ : fderiv ℝ (ψ p.1 ∘ d.val.symm) x v =
            fderiv ℝ (ψ p.1 ∘ (ch p.1).val.symm) (T x) (fderiv ℝ T x v) := by
          have hψ_eq : ψ p.1 ∘ d.val.symm =ᶠ[𝓝 x] (ψ p.1 ∘ (ch p.1).val.symm) ∘ T := by
            filter_upwards [hopen.mem_nhds hx_src] with w hw
            have hw2 : d.val.symm w ∈ (ch p.1).val.source := hw.2
            simp only [Function.comp_apply, T]; rw [(ch p.1).val.left_inv hw2]
          have hψ_c_at : ContDiffAt ℝ ∞ (ψ p.1 ∘ (ch p.1).val.symm) (T x) := by
            have hTx_tgt : T x ∈ (ch p.1).val.target := (ch p.1).val.map_source hxs
            have hb_at := ((hb_props p.1).1 (ch p.1)).contDiffAt ((ch p.1).val.open_target.mem_nhds hTx_tgt)
            have hS_at := (hS_cd (ch p.1)).contDiffAt ((ch p.1).val.open_target.mem_nhds hTx_tgt)
            have hS_pos : 0 < (S ∘ (ch p.1).val.symm) (T x) := by
              simp only [Function.comp_apply, T]; rw [(ch p.1).val.left_inv hxs]; exact hS_pos_C _ hxC
            exact hb_at.div hS_at hS_pos.ne'
          rw [hψ_eq.fderiv_eq (𝕜 := ℝ),
            fderiv_comp x (hψ_c_at.differentiableAt (by simp)) (hT_at.differentiableAt (by simp))]
          rfl
        have hmet_eq : metric (f ∘ (ch p.1).val.symm) (T x) (fderiv ℝ T x v) (fderiv ℝ T x v) =
            metric (f ∘ d.val.symm) x v v :=
          (metric_comp_biholo (fun c => (hf.2 c).1) d (ch p.1) hx hxs v).symm
        have hb1 : |fderiv ℝ (ρ_loc p) (T x) (fderiv ℝ T x v)| ≤
            2 * Real.sqrt (metric (f ∘ d.val.symm) x v v) := by
          rw [← hmet_eq, hTx]
          exact hρ_grad p z hz (fderiv ℝ T x v)
        have hb2 : |fderiv ℝ (ψ p.1 ∘ (ch p.1).val.symm) (T x) (fderiv ℝ T x v)| ≤
            B_p p * Real.sqrt (metric (f ∘ d.val.symm) x v v) := by
          rw [← hmet_eq, hTx]
          exact hBp_spec p z hz (by rwa [hzy]) (fderiv ℝ T x v)
        have hb3 : |ρ_loc p (T x) - ρ0| ≤ τ := by
          rw [hTx]; dsimp [ρ0]; rw [← hzy]
          exact hρ_close p z hz
        have hrewrite : fderiv ℝ (term p ∘ d.val.symm) x v - ρ0 * fderiv ℝ (ψ p.1 ∘ d.val.symm) x v =
            ψ p.1 (d.val.symm x) * fderiv ℝ (ρ_loc p) (T x) (fderiv ℝ T x v) +
            (ρ_loc p (T x) - ρ0) * fderiv ℝ (ψ p.1 ∘ (ch p.1).val.symm) (T x) (fderiv ℝ T x v) := by
          rw [hprod, hchain_ρ, hchain_ψ]; ring
        rw [hrewrite]
        calc |ψ p.1 (d.val.symm x) * fderiv ℝ (ρ_loc p) (T x) (fderiv ℝ T x v) +
              (ρ_loc p (T x) - ρ0) * fderiv ℝ (ψ p.1 ∘ (ch p.1).val.symm) (T x) (fderiv ℝ T x v)|
            ≤ |ψ p.1 (d.val.symm x) * fderiv ℝ (ρ_loc p) (T x) (fderiv ℝ T x v)| +
              |(ρ_loc p (T x) - ρ0) * fderiv ℝ (ψ p.1 ∘ (ch p.1).val.symm) (T x) (fderiv ℝ T x v)| :=
              abs_add_le _ _
          _ = ψ p.1 (d.val.symm x) * |fderiv ℝ (ρ_loc p) (T x) (fderiv ℝ T x v)| +
              |ρ_loc p (T x) - ρ0| * |fderiv ℝ (ψ p.1 ∘ (ch p.1).val.symm) (T x) (fderiv ℝ T x v)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (hψ_nonneg p.1 _ hxC)]
          _ ≤ ψ p.1 (d.val.symm x) * (2 * Real.sqrt (metric (f ∘ d.val.symm) x v v)) +
              τ * (B_p p * Real.sqrt (metric (f ∘ d.val.symm) x v v)) := by
              have h1 := mul_le_mul_of_nonneg_left hb1 (hψ_nonneg p.1 _ hxC)
              have h2 := mul_le_mul hb3 hb2 (abs_nonneg _) (le_of_lt hτ_pos)
              linarith
          _ = (2 * ψ p.1 (d.val.symm x) + τ * B_p p) *
              Real.sqrt (metric (f ∘ d.val.symm) x v v) := by ring
      · have hopen_compl : IsOpen ((ch p.1).val.symm '' Metric.closedBall ((ch p.1).val p.1.1) (rad p.1 / 2))ᶜ :=
          hK_comp.isClosed.isOpen_compl
        have hnhds : d.val.symm ⁻¹' ((ch p.1).val.symm '' Metric.closedBall ((ch p.1).val p.1.1) (rad p.1 / 2))ᶜ ∈ 𝓝 x :=
          (d.val.symm.continuousAt hx).preimage_mem_nhds (hopen_compl.mem_nhds hyK)
        have hterm0 : term p ∘ d.val.symm =ᶠ[𝓝 x] Function.const (Model n) (0 : ℝ) := by
          filter_upwards [hnhds] with w hw
          simp only [Function.comp_apply, Function.const_apply, term]
          split_ifs with hws
          · have hb0 : b p.1 (d.val.symm w) = 0 := by
              by_contra hne; exact hw ((hb_props p.1).2.2.2 _ hne)
            simp [ψ, hb0]
          · rfl
        have hψ0 : ψ p.1 ∘ d.val.symm =ᶠ[𝓝 x] Function.const (Model n) (0 : ℝ) := by
          filter_upwards [hnhds] with w hw
          simp only [Function.comp_apply, Function.const_apply, ψ]
          have hb0 : b p.1 (d.val.symm w) = 0 := by
            by_contra hne; exact hw ((hb_props p.1).2.2.2 _ hne)
          simp [hb0]
        rw [hterm0.fderiv_eq (𝕜 := ℝ), hψ0.fderiv_eq (𝕜 := ℝ)]
        simp only [fderiv_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, mul_zero, sub_self, abs_zero]
        exact mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (hψ_nonneg p.1 _ hxC))
          (mul_nonneg (le_of_lt hτ_pos) (hBp_nn p))) (Real.sqrt_nonneg _)
    -- Sum over p ∈ F
    have hsum1 : ∑ p : F, ψ p.1 (d.val.symm x) = 1 := by
      rw [Finset.sum_coe_sort F (fun q => ψ q (d.val.symm x))]
      exact hψ_sum (d.val.symm x) hxC
    have hsub0 : fderiv ℝ (ρ_tilde ∘ d.val.symm) x v =
        ∑ p : F, (fderiv ℝ (term p ∘ d.val.symm) x v - ρ0 * fderiv ℝ (ψ p.1 ∘ d.val.symm) x v) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_ψ_deriv, mul_zero, sub_zero, hsum_term_fd]
    rw [hsub0]
    calc |∑ p : F, (fderiv ℝ (term p ∘ d.val.symm) x v - ρ0 * fderiv ℝ (ψ p.1 ∘ d.val.symm) x v)|
        ≤ ∑ p : F, |fderiv ℝ (term p ∘ d.val.symm) x v - ρ0 * fderiv ℝ (ψ p.1 ∘ d.val.symm) x v| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p : F, (2 * ψ p.1 (d.val.symm x) + τ * B_p p) *
            Real.sqrt (metric (f ∘ d.val.symm) x v v) :=
          Finset.sum_le_sum fun p _ => hterm_bound p
      _ = (2 * (∑ p : F, ψ p.1 (d.val.symm x)) + τ * B_sum) *
            Real.sqrt (metric (f ∘ d.val.symm) x v v) := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 3 * Real.sqrt (metric (f ∘ d.val.symm) x v v) := by
          rw [hsum1, mul_one]
          have hτB : τ * B_sum ≤ 1 := by
            have h1 : τ ≤ 1 / (B_sum + 1) := min_le_right _ _
            have h2 : (1 / (B_sum + 1)) * B_sum ≤ 1 := by
              rw [one_div_mul_eq_div, div_le_one (by linarith)]
              linarith
            exact le_trans (mul_le_mul_of_nonneg_right h1 hBsum_nn) h2
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  -- Define final cutoff χ on Comp y₀
  set χ : Y → ℝ := fun y => if y ∈ U then φ₀ (ρ_tilde y / R) else 0
  have hχ_supp : ∀ y, χ y ≠ 0 → y ∈ {q ∈ Comp n f y₀ | chainDist n f y₀ q ≤ 2 * R + 1} := by
    intro y hy
    by_cases hyU : y ∈ U
    · dsimp [χ] at hy; rw [if_pos hyU] at hy
      refine ⟨hyU.1, ?_⟩
      by_contra hgt; push Not at hgt
      have hcl := hρt_close y hyU
      have hrt : 2 * R ≤ ρ_tilde y := by linarith [(abs_le.mp hcl).1]
      have hdiv : 2 ≤ ρ_tilde y / R := (le_div_iff₀ hR_pos).mpr (by linarith)
      have h0 : φ₀ (ρ_tilde y / R) = 0 := by
        apply φ₀.zero_of_le_dist
        dsimp only [φ₀]
        rw [Real.dist_eq, sub_zero]
        exact le_trans hdiv (le_abs_self _)
      exact hy h0
    · dsimp [χ] at hy; rw [if_neg hyU] at hy; exact False.elim (hy rfl)
  refine ⟨χ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- HasCompactSupport χ
    exact HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedChainBall hf y₀ (2 * R + 1)) (fun y hy => hχ_supp y hy)
  · -- 0 ≤ χ y ∧ χ y ≤ 1
    intro y; dsimp [χ]; split_ifs
    · exact ⟨φ₀.nonneg, φ₀.le_one⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · -- ∀ y ∈ K, χ y = 1
    intro y hyK
    have hyU : y ∈ U := ⟨hK_sub hyK, by linarith [hM_spec y hyK]⟩
    dsimp [χ]; rw [if_pos hyU]
    apply φ₀.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hR_pos]
    rw [div_le_one hR_pos]
    have hcl := hρt_close y hyU
    have hcd_nn : 0 ≤ chainDist n f y₀ y := chainDist_nonneg f y₀ y
    have hcd_le := hM_spec y hyK
    rw [abs_le] at hcl ⊢
    exact ⟨by linarith, by linarith⟩
  · -- ∀ y ∉ Comp y₀, χ y = 0
    intro y hy
    dsimp [χ]; rw [if_neg (fun h => hy h.1)]
  · -- ContDiffOn ℝ ∞ (χ ∘ c⁻¹) c.target
    intro c x hx
    by_cases hxU : c.val.symm x ∈ U
    · have hnhds : c.val.symm ⁻¹' U ∈ 𝓝 x :=
        (c.val.symm.continuousAt hx).preimage_mem_nhds (hU_open.mem_nhds hxU)
      have heq : χ ∘ c.val.symm =ᶠ[𝓝 x] (φ₀ : ℝ → ℝ) ∘ (fun w => ρ_tilde (c.val.symm w) / R) := by
        filter_upwards [hnhds] with w hw
        have hwU : c.val.symm w ∈ U := hw
        simp only [Function.comp_apply, χ, if_pos hwU]
      have hρt_at : ContDiffAt ℝ ∞ (ρ_tilde ∘ c.val.symm) x := by
        have hsum : ρ_tilde ∘ c.val.symm = fun w => ∑ p : F, (term p ∘ c.val.symm) w := by
          ext w; simp [ρ_tilde]
        rw [hsum]
        exact ContDiffAt.sum fun p _ => hterm_cd p c x hx hxU
      exact (((φ₀.contDiff : ContDiff ℝ ∞ φ₀).contDiffAt.comp x (hρt_at.div_const R)).congr_of_eventuallyEq
        heq).contDiffWithinAt
    · have hK_closed : IsClosed {q ∈ Comp n f y₀ | chainDist n f y₀ q ≤ 2 * R + 1} :=
        isClosed_closedChainBall hf y₀ (2 * R + 1)
      have hx_not_K : c.val.symm x ∉ {q ∈ Comp n f y₀ | chainDist n f y₀ q ≤ 2 * R + 1} := by
        intro hmem; apply hxU
        refine ⟨hmem.1, ?_⟩
        linarith [hmem.2]
      have hnhds : c.val.symm ⁻¹' ({q ∈ Comp n f y₀ | chainDist n f y₀ q ≤ 2 * R + 1}ᶜ) ∈ 𝓝 x :=
        (c.val.symm.continuousAt hx).preimage_mem_nhds (hK_closed.isOpen_compl.mem_nhds hx_not_K)
      have heq : χ ∘ c.val.symm =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [hnhds] with w hw
        by_contra hne
        exact hw (hχ_supp (c.val.symm w) hne)
      exact (contDiffAt_const.congr_of_eventuallyEq heq).contDiffWithinAt
  · -- Gradient bound |fderiv ℝ (χ ∘ c⁻¹) x v| ≤ ε * √(metric (f ∘ c⁻¹) x v v)
    intro c x hx v
    by_cases hxU : c.val.symm x ∈ U
    · have hnhds : c.val.symm ⁻¹' U ∈ 𝓝 x :=
        (c.val.symm.continuousAt hx).preimage_mem_nhds (hU_open.mem_nhds hxU)
      have heq : χ ∘ c.val.symm =ᶠ[𝓝 x] (φ₀ : ℝ → ℝ) ∘ (fun w => ρ_tilde (c.val.symm w) / R) := by
        filter_upwards [hnhds] with w hw
        have hwU : c.val.symm w ∈ U := hw
        simp only [Function.comp_apply, χ, if_pos hwU]
      have hρt_at : ContDiffAt ℝ ∞ (ρ_tilde ∘ c.val.symm) x := by
        have hsum : ρ_tilde ∘ c.val.symm = fun w => ∑ p : F, (term p ∘ c.val.symm) w := by
          ext w; simp [ρ_tilde]
        rw [hsum]
        exact ContDiffAt.sum fun p _ => hterm_cd p c x hx hxU
      have hρt_diff : DifferentiableAt ℝ (ρ_tilde ∘ c.val.symm) x :=
        hρt_at.differentiableAt (by simp)
      have hdiv_fd : HasFDerivAt (fun w => ρ_tilde (c.val.symm w) / R)
          ((1 / R) • fderiv ℝ (ρ_tilde ∘ c.val.symm) x) x := by
        simpa [div_eq_inv_mul, smul_eq_mul] using
          hρt_diff.hasFDerivAt.const_mul (1 / R)
      have hφ_deriv : HasDerivAt (φ₀ : ℝ → ℝ) (deriv φ₀ (ρ_tilde (c.val.symm x) / R))
          (ρ_tilde (c.val.symm x) / R) :=
        ((φ₀.contDiff : ContDiff ℝ ∞ φ₀).differentiable (by simp) _).hasDerivAt
      have hcomp_fd := hφ_deriv.comp_hasFDerivAt x hdiv_fd
      rw [heq.fderiv_eq (𝕜 := ℝ), hcomp_fd.fderiv]
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
      rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hR_pos)]
      have hg := hρt_grad c x hx hxU v
      have hd := hφ₀_deriv_le (ρ_tilde (c.val.symm x) / R)
      have hsq_nn : 0 ≤ Real.sqrt (metric (f ∘ c.val.symm) x v v) := Real.sqrt_nonneg _
      calc |deriv φ₀ (ρ_tilde (c.val.symm x) / R)| * ((1 / R) * |fderiv ℝ (ρ_tilde ∘ c.val.symm) x v|)
          ≤ L * ((1 / R) * (3 * Real.sqrt (metric (f ∘ c.val.symm) x v v))) := by
            refine mul_le_mul hd ?_ (by positivity) (le_of_lt hL_pos)
            exact mul_le_mul_of_nonneg_left hg (by positivity)
        _ = (3 * L / R) * Real.sqrt (metric (f ∘ c.val.symm) x v v) := by ring
        _ ≤ ε * Real.sqrt (metric (f ∘ c.val.symm) x v v) :=
            mul_le_mul_of_nonneg_right hR_eps hsq_nn
    · have hK_closed : IsClosed {q ∈ Comp n f y₀ | chainDist n f y₀ q ≤ 2 * R + 1} :=
        isClosed_closedChainBall hf y₀ (2 * R + 1)
      have hx_not_K : c.val.symm x ∉ {q ∈ Comp n f y₀ | chainDist n f y₀ q ≤ 2 * R + 1} := by
        intro hmem; apply hxU; exact ⟨hmem.1, by linarith [hmem.2]⟩
      have hnhds : c.val.symm ⁻¹' ({q ∈ Comp n f y₀ | chainDist n f y₀ q ≤ 2 * R + 1}ᶜ) ∈ 𝓝 x :=
        (c.val.symm.continuousAt hx).preimage_mem_nhds (hK_closed.isOpen_compl.mem_nhds hx_not_K)
      have heq : χ ∘ c.val.symm =ᶠ[𝓝 x] Function.const (Model n) (0 : ℝ) := by
        filter_upwards [hnhds] with w hw
        by_contra hne; exact hw (hχ_supp (c.val.symm w) hne)
      rw [heq.fderiv_eq (𝕜 := ℝ)]
      simp only [fderiv_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, abs_zero]
      exact mul_nonneg (le_of_lt hε) (Real.sqrt_nonneg _)

/-! ### Section 6: Assembly across connected components (full proof of H1) -/

theorem hasCutoffExhaustion_of_potential [CompleteSpace Y] [IsManifold 𝓘(ℂ, Model n) ∞ Y]
    {f : Y → ℝ} (hf : potential n f) :
    ∀ (K : Set Y), IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∃ χ : Y → ℝ,
        HasCompactSupport χ ∧
        (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧
        (∀ y ∈ K, χ y = 1) ∧
        (∀ c : Chart n Y, ContDiffOn ℝ ∞ (χ ∘ c.val.symm) c.val.target) ∧
        (∀ c : Chart n Y, ∀ x ∈ c.val.target, ∀ v : Model n,
          |fderiv ℝ (χ ∘ c.val.symm) x v| ≤ ε * Real.sqrt (metric (f ∘ c.val.symm) x v v)) := by
  intro K hK ε hε
  -- Cover compact K by finitely many open components Comp y
  have hK_cov : K ⊆ ⋃ p : K, Comp n f p.1 :=
    fun p hp => Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Reachable.refl f p⟩
  obtain ⟨F₀, hF₀_cov⟩ := hK.elim_finite_subcover (fun p : K => Comp n f p.1)
    (fun p => isOpen_comp hf p.1) hK_cov
  -- Deduplicate components so they are pairwise disjoint
  classical
  let reps : Finset Y := (F₀.image Subtype.val).toList.foldl
    (fun acc y => if ∃ z ∈ acc, Reachable n f z y then acc else insert y acc) ∅
  have hreps_sub : ∀ y ∈ F₀.image Subtype.val, ∃ z ∈ reps, Reachable n f z y := by
    have hinv : ∀ (l : List Y) (init : Finset Y),
        (∀ a ∈ init, ∃ z ∈ l.foldl (fun acc y => if ∃ z ∈ acc, Reachable n f z y then acc else insert y acc) init,
          Reachable n f z a) ∧
        (∀ a ∈ l, ∃ z ∈ l.foldl (fun acc y => if ∃ z ∈ acc, Reachable n f z y then acc else insert y acc) init,
          Reachable n f z a) := by
      intro l
      induction l with
      | nil =>
        intro init
        exact ⟨fun a ha => ⟨a, ha, Reachable.refl f a⟩, fun _ h => False.elim (List.not_mem_nil h)⟩
      | cons hd tl ih =>
        intro init
        simp only [List.foldl_cons]
        by_cases hex : ∃ z ∈ init, Reachable n f z hd
        · rw [if_pos hex]
          obtain ⟨ih1, ih2⟩ := ih init
          refine ⟨ih1, fun a ha => ?_⟩
          rcases List.mem_cons.mp ha with rfl | htl
          · rcases hex with ⟨z₀, hz₀, hreach⟩
            obtain ⟨z, hz, hzz₀⟩ := ih1 z₀ hz₀
            exact ⟨z, hz, hzz₀.trans hreach⟩
          · exact ih2 a htl
        · rw [if_neg hex]
          obtain ⟨ih1, ih2⟩ := ih (insert hd init)
          refine ⟨fun a ha => ih1 a (Finset.mem_insert_of_mem ha), fun a ha => ?_⟩
          rcases List.mem_cons.mp ha with rfl | htl
          · exact ih1 a (Finset.mem_insert_self a init)
          · exact ih2 a htl
    intro y hy
    exact (hinv _ ∅).2 y (Finset.mem_toList.mpr hy)
  have hreps_disj : ∀ z₁ ∈ reps, ∀ z₂ ∈ reps, z₁ ≠ z₂ → ¬ Reachable n f z₁ z₂ := by
    have hinv : ∀ (l : List Y) (init : Finset Y),
        (∀ z₁ ∈ init, ∀ z₂ ∈ init, z₁ ≠ z₂ → ¬ Reachable n f z₁ z₂) →
        ∀ z₁ ∈ l.foldl (fun acc y => if ∃ z ∈ acc, Reachable n f z y then acc else insert y acc) init,
        ∀ z₂ ∈ l.foldl (fun acc y => if ∃ z ∈ acc, Reachable n f z y then acc else insert y acc) init,
          z₁ ≠ z₂ → ¬ Reachable n f z₁ z₂ := by
      intro l
      induction l with
      | nil => intro init h; exact h
      | cons hd tl ih =>
        intro init h
        simp only [List.foldl_cons]
        by_cases hex : ∃ z ∈ init, Reachable n f z hd
        · rw [if_pos hex]; exact ih init h
        · rw [if_neg hex]
          refine ih (insert hd init) ?_
          intro z₁ hz₁ z₂ hz₂ hne hreach
          rcases Finset.mem_insert.mp hz₁ with rfl | hz₁' <;>
          rcases Finset.mem_insert.mp hz₂ with rfl | hz₂'
          · exact hne rfl
          · exact hex ⟨z₂, hz₂', hreach.symm⟩
          · exact hex ⟨z₁, hz₁', hreach⟩
          · exact h z₁ hz₁' z₂ hz₂' hne hreach
    exact hinv _ ∅ (fun _ h => False.elim (Finset.notMem_empty _ h))
  have hK_cov_reps : K ⊆ ⋃ z ∈ reps, Comp n f z := by
    intro y hyK
    have hmem := hF₀_cov hyK
    simp only [Set.mem_iUnion, exists_prop] at hmem
    rcases hmem with ⟨p, hpF, hp_reach⟩
    obtain ⟨z, hz_reps, hz_reach⟩ := hreps_sub p.1 (Finset.mem_image_of_mem Subtype.val hpF)
    exact Set.mem_iUnion₂.mpr ⟨z, hz_reps, hz_reach.trans hp_reach⟩
  -- Build cutoff χ_z on each component Comp z for z ∈ reps
  have hex_comp : ∀ z : reps, ∃ χ_z : Y → ℝ,
      HasCompactSupport χ_z ∧
      (∀ y, 0 ≤ χ_z y ∧ χ_z y ≤ 1) ∧
      (∀ y ∈ K ∩ Comp n f z.1, χ_z y = 1) ∧
      (∀ y, y ∉ Comp n f z.1 → χ_z y = 0) ∧
      (∀ c : Chart n Y, ContDiffOn ℝ ∞ (χ_z ∘ c.val.symm) c.val.target) ∧
      (∀ c : Chart n Y, ∀ x ∈ c.val.target, ∀ v : Model n,
        |fderiv ℝ (χ_z ∘ c.val.symm) x v| ≤ ε * Real.sqrt (metric (f ∘ c.val.symm) x v v)) := by
    intro z
    exact cutoff_on_comp hf z.1 (hK.inter_right (isClosed_comp hf z.1)) Set.inter_subset_right hε
  choose χ_comp hχ_cs hχ_01 hχ_one hχ_zero hχ_cd hχ_grad using hex_comp
  set χ : Y → ℝ := fun y => ∑ z : reps, χ_comp z y
  have hdisj_at : ∀ y : Y, ∀ z₁ z₂ : reps, z₁ ≠ z₂ → y ∈ Comp n f z₁.1 → y ∉ Comp n f z₂.1 := by
    intro y z₁ z₂ hne hy1 hy2
    exact hreps_disj z₁.1 z₁.2 z₂.1 z₂.2 (fun h => hne (Subtype.ext h)) (hy1.trans hy2.symm)
  refine ⟨χ, ?_, ?_, ?_, ?_, ?_⟩
  · -- HasCompactSupport χ
    have hsub : Function.support χ ⊆ ⋃ z : reps, tsupport (χ_comp z) := by
      intro y hy
      rw [Function.mem_support] at hy
      have hex : ∃ z : reps, χ_comp z y ≠ 0 := by
        by_contra hall; push Not at hall
        apply hy; simp [χ, hall]
      rcases hex with ⟨z, hz⟩
      exact Set.mem_iUnion.mpr ⟨z, subset_tsupport _ hz⟩
    exact HasCompactSupport.of_support_subset_isCompact
      (isCompact_iUnion fun z => hχ_cs z) hsub
  · -- 0 ≤ χ y ∧ χ y ≤ 1
    intro y
    refine ⟨Finset.sum_nonneg fun z _ => (hχ_01 z y).1, ?_⟩
    by_cases hex : ∃ z : reps, y ∈ Comp n f z.1
    · rcases hex with ⟨z₀, hz₀⟩
      have heq : χ y = χ_comp z₀ y := by
        dsimp [χ]
        rw [Finset.sum_eq_single z₀]
        · intro z _ hne; exact hχ_zero z y (hdisj_at y z₀ z hne.symm hz₀)
        · intro h; exact False.elim (h (Finset.mem_univ z₀))
      rw [heq]; exact (hχ_01 z₀ y).2
    · push Not at hex
      have heq : χ y = 0 := by
        dsimp [χ]
        exact Finset.sum_eq_zero fun z _ => hχ_zero z y (hex z)
      rw [heq]; exact zero_le_one
  · -- ∀ y ∈ K, χ y = 1
    intro y hyK
    have hmem := hK_cov_reps hyK
    simp only [Set.mem_iUnion, exists_prop] at hmem
    rcases hmem with ⟨z₀, hz₀_reps, hy_comp⟩
    set z₀' : reps := ⟨z₀, hz₀_reps⟩
    have heq : χ y = χ_comp z₀' y := by
      dsimp [χ]
      rw [Finset.sum_eq_single z₀']
      · intro z _ hne; exact hχ_zero z y (hdisj_at y z₀' z hne.symm hy_comp)
      · intro h; exact False.elim (h (Finset.mem_univ z₀'))
    rw [heq]; exact hχ_one z₀' y ⟨hyK, hy_comp⟩
  · -- ContDiffOn ℝ ∞ (χ ∘ c⁻¹) c.target
    intro c
    have heq : χ ∘ c.val.symm = fun x => ∑ z : reps, (χ_comp z ∘ c.val.symm) x := by
      ext x; simp [χ]
    rw [heq]
    exact ContDiffOn.sum fun z _ => hχ_cd z c
  · -- Gradient bound
    intro c x hx v
    by_cases hex : ∃ z : reps, c.val.symm x ∈ Comp n f z.1
    · rcases hex with ⟨z₀, hz₀⟩
      have hnhds : c.val.symm ⁻¹' Comp n f z₀.1 ∈ 𝓝 x :=
        (c.val.symm.continuousAt hx).preimage_mem_nhds ((isOpen_comp hf z₀.1).mem_nhds hz₀)
      have heq : χ ∘ c.val.symm =ᶠ[𝓝 x] χ_comp z₀ ∘ c.val.symm := by
        filter_upwards [hnhds] with w hw
        simp only [Function.comp_apply, χ]
        rw [Finset.sum_eq_single z₀]
        · intro z _ hne; exact hχ_zero z _ (hdisj_at _ z₀ z hne.symm hw)
        · intro h; exact False.elim (h (Finset.mem_univ z₀))
      rw [heq.fderiv_eq (𝕜 := ℝ)]
      exact hχ_grad z₀ c x hx v
    · push Not at hex
      have hclosed : IsClosed (⋃ z : reps, Comp n f z.1) :=
        isClosed_iUnion_of_finite fun z => isClosed_comp hf z.1
      have hnot_in : c.val.symm x ∉ ⋃ z : reps, Comp n f z.1 := by
        simp only [Set.mem_iUnion, not_exists]; exact hex
      have hnhds : c.val.symm ⁻¹' (⋃ z : reps, Comp n f z.1)ᶜ ∈ 𝓝 x :=
        (c.val.symm.continuousAt hx).preimage_mem_nhds (hclosed.isOpen_compl.mem_nhds hnot_in)
      have heq : χ ∘ c.val.symm =ᶠ[𝓝 x] Function.const (Model n) (0 : ℝ) := by
        filter_upwards [hnhds] with w hw
        simp only [Function.comp_apply, Function.const_apply, χ]
        refine Finset.sum_eq_zero fun z _ => hχ_zero z _ ?_
        intro hmem; exact hw (Set.mem_iUnion.mpr ⟨z, hmem⟩)
      rw [heq.fderiv_eq (𝕜 := ℝ)]
      simp only [fderiv_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, abs_zero]
      exact mul_nonneg (le_of_lt hε) (Real.sqrt_nonneg _)

end OMA.P_mo_304034_R1_H1

theorem OMA.solution : OMA.R_mo_304034_R1.H1 := by
  intro n Y _ _ _ _ f hf
  exact OMA.P_mo_304034_R1_H1.hasCutoffExhaustion_of_potential hf


