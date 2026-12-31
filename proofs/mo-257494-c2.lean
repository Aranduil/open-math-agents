import OMAStatements.S_mo_257494_c2

namespace OMA.P_mo_257494_c2

open MeasureTheory Set Filter Topology OMA.S_mo_257494_c2

private lemma max_zero_lipschitz (u w : ℝ) : |max u 0 - max w 0| ≤ |u - w| := by
  rw [abs_le]
  constructor
  · have h1 := le_abs_self (w - u)
    have h2 : |w - u| = |u - w| := abs_sub_comm w u
    have h3 : max w 0 ≤ max u 0 + |u - w| := max_le (by linarith [le_max_left u 0]) (by linarith [le_max_right u 0, abs_nonneg (u - w)])
    linarith
  · have h1 := le_abs_self (u - w)
    have h3 : max u 0 ≤ max w 0 + |u - w| := max_le (by linarith [le_max_left w 0]) (by linarith [le_max_right w 0, abs_nonneg (u - w)])
    linarith

private lemma continuousOn_max_sub {S : Set ℝ} {h : ℝ → ℝ} (hh : ContinuousOn h S) (y x : ℝ) :
    ContinuousOn (fun v => max (h v - y - x) 0) S :=
  fun v hv => (((hh v hv).sub continuousWithinAt_const).sub continuousWithinAt_const).max continuousWithinAt_const

private lemma intervalIntegrable_of_continuousOn_subset {a b u w : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hu : u ∈ Icc a b) (hw : w ∈ Icc a b) :
    IntervalIntegrable f volume u w := by
  exact (hf.mono (uIcc_subset_Icc hu hw)).intervalIntegrable

lemma fixed_integral_hasDerivAt {p q y x₀ : ℝ} {h : ℝ → ℝ} (hpq : p ≤ q)
    (hh : ContinuousOn h (Icc p q)) (hnull : volume {v ∈ Icc p q | h v = y + x₀} = 0) :
    HasDerivAt (fun x => ∫ v in p..q, max (h v - y - x) 0)
      (-∫ v in p..q, if y + x₀ < h v then (1 : ℝ) else 0) x₀ := by
  have hint_pos : ∀ x : ℝ, IntervalIntegrable (fun v => max (h v - y - x) 0) volume p q := by
    intro x
    exact ((hh.sub continuousOn_const).sub continuousOn_const |>.sup continuousOn_const).intervalIntegrable_of_Icc hpq
  have hrhs_meas : AEStronglyMeasurable (fun v => if y + x₀ < h v then (1 : ℝ) else 0)
      (volume.restrict (Ioc p q)) := by
    have hS : NullMeasurableSet {v | y + x₀ < h v} (volume.restrict (Ioc p q)) := by
      have hm : AEMeasurable h (volume.restrict (Ioc p q)) :=
        (hh.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc
      exact hm.nullMeasurable measurableSet_Ioi
    refine (aestronglyMeasurable_const (b := (1 : ℝ))).indicator₀ hS |>.congr ?_
    exact ae_of_all _ fun v => by simp [Set.indicator_apply]
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hslope_eq : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      t⁻¹ • ((∫ v in p..q, max (h v - y - (x₀ + t)) 0) - ∫ v in p..q, max (h v - y - x₀) 0) =
        ∫ v in Ioc p q, (max (h v - y - (x₀ + t)) 0 - max (h v - y - x₀) 0) / t := by
    filter_upwards [self_mem_nhdsWithin] with t _
    rw [← intervalIntegral.integral_sub (hint_pos (x₀ + t)) (hint_pos x₀),
      intervalIntegral.integral_of_le hpq, smul_eq_mul, ← integral_const_mul]
    congr 1; funext v; ring
  have htarget : -∫ v in p..q, (if y + x₀ < h v then (1 : ℝ) else 0) =
      ∫ v in Ioc p q, (if y + x₀ < h v then (-1 : ℝ) else 0) := by
    rw [intervalIntegral.integral_of_le hpq, ← integral_neg]
    congr 1; funext v; split_ifs <;> ring
  rw [htarget]
  refine (tendsto_congr' hslope_eq).mpr ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun t => ?_
    have hc : ContinuousOn (fun v => (max (h v - y - (x₀ + t)) 0 - max (h v - y - x₀) 0) / t) (Icc p q) := by
      have h1 : ContinuousOn (fun v => max (h v - y - (x₀ + t)) 0) (Icc p q) :=
        continuousOn_max_sub hh y (x₀ + t)
      have h2 : ContinuousOn (fun v => max (h v - y - x₀) 0) (Icc p q) :=
        continuousOn_max_sub hh y x₀
      exact (h1.sub h2).div_const t
    exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [self_mem_nhdsWithin] with t ht
    refine ae_of_all _ fun v => ?_
    rw [Real.norm_eq_abs, abs_div]
    have ht0 : 0 < |t| := abs_pos.mpr (Set.mem_compl_singleton_iff.mp ht)
    rw [div_le_one ht0]
    have hlip := max_zero_lipschitz (h v - y - (x₀ + t)) (h v - y - x₀)
    have hsub : h v - y - (x₀ + t) - (h v - y - x₀) = -t := by ring
    simpa [hsub] using hlip
  · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
  · have hne_ae : ∀ᵐ v ∂(volume.restrict (Ioc p q)), h v ≠ y + x₀ := by
      rw [ae_iff]
      have hsub : {v | ¬ h v ≠ y + x₀} ∩ Ioc p q ⊆ {v ∈ Icc p q | h v = y + x₀} := by
        intro v ⟨h1, h2⟩; exact ⟨Ioc_subset_Icc_self h2, not_not.mp h1⟩
      rw [Measure.restrict_apply']
      · exact measure_mono_null hsub hnull
      · exact measurableSet_Ioc
    filter_upwards [hne_ae] with v hv
    by_cases hgt : y + x₀ < h v
    · rw [if_pos hgt]
      refine tendsto_const_nhds.congr' ?_
      have hpos : 0 < h v - y - x₀ := by linarith
      have hmem : Metric.ball (0 : ℝ) (h v - y - x₀) ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hpos
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht ht0
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      have h1 : 0 ≤ h v - y - (x₀ + t) := by linarith [(abs_lt.mp ht).2]
      have h2 : 0 ≤ h v - y - x₀ := hpos.le
      rw [max_eq_left h1, max_eq_left h2]
      have htnz : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht0
      field_simp [htnz]
      ring
    · rw [if_neg hgt]
      have hlt : h v < y + x₀ := lt_of_le_of_ne (le_of_not_gt hgt) hv
      refine tendsto_const_nhds.congr' ?_
      have hpos : 0 < y + x₀ - h v := by linarith
      have hmem : Metric.ball (0 : ℝ) (y + x₀ - h v) ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hpos
      filter_upwards [nhdsWithin_le_nhds hmem] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      have h1 : h v - y - (x₀ + t) ≤ 0 := by linarith [(abs_lt.mp ht).1]
      have h2 : h v - y - x₀ ≤ 0 := by linarith
      rw [max_eq_right h1, max_eq_right h2]
      simp

lemma cutoff_exists_and_unique {a b : ℝ} {φ : ℝ → ℝ} (hab : a < b)
    (hcont : ContinuousOn φ (Icc a b)) (hmono : StrictMonoOn φ (Icc a b))
    {w : ℝ} (hw : w ∈ Icc (φ a) (φ b)) :
    ∃! v : ℝ, v ∈ Icc a b ∧ φ v = w := by
  have himg := intermediate_value_Icc hab.le hcont hw
  obtain ⟨v, hv, hφv⟩ := himg
  refine ⟨v, ⟨hv, hφv⟩, ?_⟩
  intro u ⟨hu, hφu⟩
  exact hmono.injOn hu hv (hφu.trans hφv.symm)

lemma fgen_eq_split {a b y x v₁ : ℝ} {h : ℝ → ℝ} (hv₁ : v₁ ∈ Icc a b)
    (hh : ContinuousOn h (Icc a b))
    (hmono : StrictMonoOn (fun v => v - h v) (Icc a b)) (hcut : v₁ - h v₁ = -x) :
    Fgen a b y h x = ∫ v in v₁..b, max (h v - y - x) 0 := by
  have hfg : ∀ v ∈ Icc a b,
      (if 0 ≤ v + x - h v then max (h v - y - x) 0 else 0) =
        if v₁ ≤ v then max (h v - y - x) 0 else 0 := by
    intro v hv
    have hiff : 0 ≤ v + x - h v ↔ v₁ ≤ v := by
      have h0 : 0 ≤ v + x - h v ↔ v₁ - h v₁ ≤ v - h v := by
        constructor <;> intro h' <;> linarith
      rw [h0]
      exact hmono.le_iff_le hv₁ hv
    simp [hiff]
  unfold Fgen
  rw [intervalIntegral.integral_of_le (hv₁.1.trans hv₁.2),
      intervalIntegral.integral_of_le hv₁.2]
  have heq1 : ∫ v in Ioc a b, (if 0 ≤ v + x - h v then max (h v - y - x) 0 else 0) =
      ∫ v in Ioc a b, (if v₁ ≤ v then max (h v - y - x) 0 else 0) :=
    setIntegral_congr_fun measurableSet_Ioc fun v hv => hfg v (Ioc_subset_Icc_self hv)
  rw [heq1]
  have hsplit_union : Ioc a b = Ioc a v₁ ∪ Ioc v₁ b := (Ioc_union_Ioc_eq_Ioc hv₁.1 hv₁.2).symm
  have hdisj : Disjoint (Ioc a v₁) (Ioc v₁ b) := Ioc_disjoint_Ioc_of_le le_rfl
  have hint_max : IntegrableOn (fun v => max (h v - y - x) 0) (Ioc a b) volume :=
    ((((hh.sub continuousOn_const).sub continuousOn_const).sup continuousOn_const).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  have hint_ind : IntegrableOn (fun v => if v₁ ≤ v then max (h v - y - x) 0 else 0) (Ioc a b) volume := by
    refine hint_max.mono' ?_ ?_
    · have hc : AEStronglyMeasurable (fun v => max (h v - y - x) 0) (volume.restrict (Ioc a b)) :=
        hint_max.aestronglyMeasurable
      refine (hc.indicator (measurableSet_Ici (a := v₁))).congr ?_
      exact ae_of_all _ fun v => by simp [Set.indicator_apply]
    · refine ae_of_all _ fun v => ?_
      by_cases hle : v₁ ≤ v
      · simp [hle, Real.norm_eq_abs, abs_of_nonneg (le_max_right (h v - y - x) 0)]
      · simp [hle, le_max_right (h v - y - x) 0]
  rw [hsplit_union, setIntegral_union hdisj measurableSet_Ioc
    (hint_ind.mono_set (Ioc_subset_Ioc_right hv₁.2))
    (hint_ind.mono_set (Ioc_subset_Ioc_left hv₁.1))]
  have hleft : ∫ v in Ioc a v₁, (if v₁ ≤ v then max (h v - y - x) 0 else 0) = 0 := by
    have hlt_ae : ∀ᵐ v ∂(volume.restrict (Ioc a v₁)), v < v₁ := by
      rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc]
      have hsub : {v | ¬ v < v₁} ∩ Ioc a v₁ ⊆ {v₁} := by
        intro v ⟨h1, h2⟩; exact le_antisymm h2.2 (le_of_not_gt h1)
      exact measure_mono_null hsub Real.volume_singleton
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hlt_ae] with v hv
    simp [not_le_of_gt hv]
  have hright : ∫ v in Ioc v₁ b, (if v₁ ≤ v then max (h v - y - x) 0 else 0) =
      ∫ v in Ioc v₁ b, max (h v - y - x) 0 :=
    setIntegral_congr_fun measurableSet_Ioc fun v hv => if_pos hv.1.le
  rw [hleft, zero_add, hright]

lemma cutoff_continuous_and_deriv {a b v₀ x₀ d : ℝ} {h : ℝ → ℝ} (hab : a < b)
    (hh : ContinuousOn h (Icc a b))
    (hmono : StrictMonoOn (fun v => v - h v) (Icc a b))
    (hv₀ : v₀ ∈ Icc a b) (hcut₀ : v₀ - h v₀ = -x₀)
    (hd : HasDerivAt h d v₀) (hd1 : d < 1) :
    let φ : ℝ → ℝ := fun v => v - h v
    ∃ v₁ : ℝ → ℝ,
      v₁ x₀ = v₀ ∧
      (∀ x : ℝ, -x ∈ Icc (φ a) (φ b) → v₁ x ∈ Icc a b ∧ φ (v₁ x) = -x) ∧
      ContinuousWithinAt v₁ {x | -x ∈ Icc (φ a) (φ b)} x₀ ∧
      HasDerivWithinAt v₁ (-1 / (1 - d)) {x | -x ∈ Icc (φ a) (φ b)} x₀ := by
  intro φ
  have hφ_cont : ContinuousOn φ (Icc a b) := continuousOn_id.sub hh
  let S : Set ℝ := {x | -x ∈ Icc (φ a) (φ b)}
  let v₁ : ℝ → ℝ := fun x =>
    if hx : -x ∈ Icc (φ a) (φ b) then
      Classical.choose (cutoff_exists_and_unique hab hφ_cont hmono hx).exists
    else v₀
  have hv₁_spec : ∀ x : ℝ, -x ∈ Icc (φ a) (φ b) → v₁ x ∈ Icc a b ∧ φ (v₁ x) = -x := by
    intro x hx
    simp only [v₁, dif_pos hx]
    exact Classical.choose_spec (cutoff_exists_and_unique hab hφ_cont hmono hx).exists
  have hv₁_x₀ : v₁ x₀ = v₀ := by
    have hx₀ : -x₀ ∈ Icc (φ a) (φ b) := by
      rw [← hcut₀]
      exact ⟨hmono.monotoneOn (left_mem_Icc.mpr hab.le) hv₀ hv₀.1,
             hmono.monotoneOn hv₀ (right_mem_Icc.mpr hab.le) hv₀.2⟩
    obtain ⟨hmem, heq⟩ := hv₁_spec x₀ hx₀
    exact hmono.injOn hmem hv₀ (heq.trans hcut₀.symm)
  have hv₁_cont : ContinuousWithinAt v₁ S x₀ := by
    rw [ContinuousWithinAt, hv₁_x₀, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let l : ℝ := max a (v₀ - ε / 2)
    let r : ℝ := min b (v₀ + ε / 2)
    have hl_mem : l ∈ Icc a b := ⟨le_max_left _ _, max_le hab.le (by linarith [hv₀.2])⟩
    have hr_mem : r ∈ Icc a b := ⟨le_min hab.le (by linarith [hv₀.1]), min_le_left _ _⟩
    have hlo : φ l ≤ -x₀ := by
      have : l ≤ v₀ := max_le hv₀.1 (by linarith)
      linarith [hmono.monotoneOn hl_mem hv₀ this]
    have hhi : -x₀ ≤ φ r := by
      have : v₀ ≤ r := le_min hv₀.2 (by linarith)
      linarith [hmono.monotoneOn hv₀ hr_mem this]
    have hgap_l : l < v₀ → -x₀ - φ l > 0 := by
      intro hl; have hm := hmono hl_mem hv₀ hl; change φ l < φ v₀ at hm; linarith
    have hgap_r : v₀ < r → φ r - (-x₀) > 0 := by
      intro hr; have hm := hmono hv₀ hr_mem hr; change φ v₀ < φ r at hm; linarith
    let δ₁ : ℝ := if l < v₀ then -x₀ - φ l else 1
    let δ₂ : ℝ := if v₀ < r then φ r - (-x₀) else 1
    have hδ₁ : 0 < δ₁ := by
      dsimp [δ₁]; split_ifs with hlt
      · exact hgap_l hlt
      · norm_num
    have hδ₂ : 0 < δ₂ := by
      dsimp [δ₂]; split_ifs with hlt
      · exact hgap_r hlt
      · norm_num
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
    intro x hxS hdist
    obtain ⟨hv_mem, hφv⟩ := hv₁_spec x hxS
    rw [Real.dist_eq] at hdist ⊢
    have hl_le : l ≤ v₁ x := by
      by_cases hlt : l < v₀
      · have hδ : δ₁ = -x₀ - φ l := if_pos hlt
        have hlt_φ : φ l < φ (v₁ x) := by
          have := (abs_lt.mp (lt_of_lt_of_le hdist (min_le_left _ _))).2
          linarith
        exact (hmono.lt_iff_lt hl_mem hv_mem).mp hlt_φ |>.le
      · have hla : l = a := by
          have hvl : v₀ ≤ l := le_of_not_gt hlt
          rcases max_choice a (v₀ - ε / 2) with h1 | h2
          · change max a (v₀ - ε / 2) = a; exact h1
          · exfalso; linarith [show l = v₀ - ε / 2 from h2]
        rw [hla]; exact hv_mem.1
    have hr_ge : v₁ x ≤ r := by
      by_cases hlt : v₀ < r
      · have hδ : δ₂ = φ r - (-x₀) := if_pos hlt
        have hlt_φ : φ (v₁ x) < φ r := by
          have := (abs_lt.mp (lt_of_lt_of_le hdist (min_le_right _ _))).1
          linarith
        exact (hmono.lt_iff_lt hv_mem hr_mem).mp hlt_φ |>.le
      · have hrb : r = b := by
          have hrv : r ≤ v₀ := le_of_not_gt hlt
          rcases min_choice b (v₀ + ε / 2) with h1 | h2
          · change min b (v₀ + ε / 2) = b; exact h1
          · exfalso; linarith [show r = v₀ + ε / 2 from h2]
        rw [hrb]; exact hv_mem.2
    have h1 : v₀ - ε / 2 ≤ v₁ x := le_trans (le_max_right _ _) hl_le
    have h2 : v₁ x ≤ v₀ + ε / 2 := le_trans hr_ge (min_le_right _ _)
    rw [abs_lt]; constructor <;> linarith
  have hφ_deriv : HasDerivAt φ (1 - d) v₀ := (hasDerivAt_id v₀).sub hd
  have h1d : 1 - d ≠ 0 := by linarith
  have hv₁_deriv : HasDerivWithinAt v₁ (-1 / (1 - d)) S x₀ := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hslope_φ : Tendsto (fun v => (φ v - φ v₀) / (v - v₀)) (𝓝[≠] v₀) (𝓝 (1 - d)) := by
      have := hasDerivAt_iff_tendsto_slope.mp hφ_deriv
      exact this.congr fun v => by rw [slope_def_field]
    have hinv_φ : Tendsto (fun v => -((v - v₀) / (φ v - φ v₀))) (𝓝[≠] v₀) (𝓝 (-1 / (1 - d))) := by
      have h1 := (hslope_φ.inv₀ h1d).neg
      simpa [div_eq_mul_inv, inv_div] using h1
    have hmaps : Tendsto v₁ (𝓝[S \ {x₀}] x₀) (𝓝[≠] v₀) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · rw [← hv₁_x₀]
        exact hv₁_cont.mono sdiff_subset
      · filter_upwards [self_mem_nhdsWithin] with x ⟨hxS, hne⟩
        intro heq
        have hφeq := (hv₁_spec x hxS).2
        have hheq : v₁ x = v₀ := heq
        rw [hheq] at hφeq
        change v₀ - h v₀ = -x at hφeq
        exact hne (show x = x₀ by linarith)
    have hcomp := hinv_φ.comp hmaps
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x ⟨hxS, hne⟩
    have hφeq := (hv₁_spec x hxS).2
    have hnum : φ (v₁ x) - φ v₀ = -(x - x₀) := by
      rw [hφeq]; change -x - (v₀ - h v₀) = -(x - x₀); linarith
    simp only [Function.comp_apply, slope_def_field, hv₁_x₀, hnum]
    have hxnz : x - x₀ ≠ 0 := sub_ne_zero.mpr hne
    field_simp [hxnz]
  exact ⟨v₁, hv₁_x₀, hv₁_spec, hv₁_cont, hv₁_deriv⟩

lemma moving_term_hasDerivWithinAt {a b y x₀ v₀ d : ℝ} {h : ℝ → ℝ} {S : Set ℝ} {v₁ : ℝ → ℝ}
    (hh : ContinuousOn h (Icc a b))
    (hv₀ : v₀ ∈ Icc a b) (hv₁_x₀ : v₁ x₀ = v₀)
    (hv₁_mem : ∀ x ∈ S, v₁ x ∈ Icc a b)
    (hv₁_deriv : HasDerivWithinAt v₁ (-1 / (1 - d)) S x₀)
    (hd1 : d < 1) :
    HasDerivWithinAt (fun x => ∫ v in v₁ x..v₀, max (h v - y - x) 0)
      (max (h v₀ - y - x₀) 0 / (1 - d)) S x₀ := by
  let g₀ : ℝ → ℝ := fun v => max (h v - y - x₀) 0
  have hg₀_cont : ContinuousOn g₀ (Icc a b) :=
    ((hh.sub continuousOn_const).sub continuousOn_const).sup continuousOn_const
  have hfirst : HasDerivWithinAt (fun x => ∫ v in v₁ x..v₀, g₀ v)
      (g₀ v₀ / (1 - d)) S x₀ := by
    have hftc : HasDerivWithinAt (fun u => ∫ v in u..v₀, g₀ v) (-g₀ v₀) (Icc a b) v₀ := by
      have hright : HasDerivWithinAt (fun u => ∫ v in v₀..u, g₀ v) (g₀ v₀) (Icc a b) v₀ := by
        rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        have hc := Metric.continuousWithinAt_iff.mp (hg₀_cont v₀ hv₀) (ε / 2) (half_pos hε)
        obtain ⟨δ, hδ, hδ_spec⟩ := hc
        refine ⟨δ, hδ, ?_⟩
        intro u ⟨hu_cc, hne⟩ hdist
        have hunz : u - v₀ ≠ 0 := sub_ne_zero.mpr hne
        have hint_u : IntervalIntegrable g₀ volume v₀ u :=
          intervalIntegrable_of_continuousOn_subset hg₀_cont hv₀ hu_cc
        have hdiff_eq : (∫ v in v₀..u, g₀ v) - (u - v₀) * g₀ v₀ =
            ∫ v in v₀..u, (g₀ v - g₀ v₀) := by
          rw [intervalIntegral.integral_sub hint_u intervalIntegrable_const]
          simp
        rw [Real.dist_eq, slope_def_field, intervalIntegral.integral_same, sub_zero]
        have hquot : (∫ v in v₀..u, g₀ v) / (u - v₀) - g₀ v₀ =
            (∫ v in v₀..u, (g₀ v - g₀ v₀)) / (u - v₀) := by
          field_simp [hunz]; linarith
        rw [hquot, abs_div]
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := v₀) (b := u)
          (f := fun v => g₀ v - g₀ v₀) (C := ε / 2) (fun v hv => by
            have hv_cc : v ∈ Icc a b := uIcc_subset_Icc hv₀ hu_cc (uIoc_subset_uIcc hv)
            have hv_dist : dist v v₀ < δ := by
              rw [Real.dist_eq] at hdist ⊢
              have hv_u := uIoc_subset_uIcc hv
              rcases le_total v₀ u with hle | hle
              · rw [uIcc_of_le hle] at hv_u
                rw [abs_lt] at hdist ⊢
                constructor <;> linarith [hv_u.1, hv_u.2]
              · rw [uIcc_of_ge hle] at hv_u
                rw [abs_lt] at hdist ⊢
                constructor <;> linarith [hv_u.1, hv_u.2]
            exact (hδ_spec hv_cc hv_dist).le.trans_eq rfl |> fun h' => by
              simpa [Real.dist_eq, Real.norm_eq_abs] using h')
        rw [Real.norm_eq_abs] at hbd
        have hdiv : |∫ v in v₀..u, (g₀ v - g₀ v₀)| / |u - v₀| ≤ ε / 2 :=
          (div_le_iff₀ (abs_pos.mpr hunz)).mpr hbd
        linarith
      have hneg : (fun u => ∫ v in u..v₀, g₀ v) = fun u => -(∫ v in v₀..u, g₀ v) := by
        funext u; exact intervalIntegral.integral_symm v₀ u
      rw [hneg]
      exact hright.neg
    have hftc' : HasDerivWithinAt (fun u => ∫ v in u..v₀, g₀ v) (-g₀ v₀) (Icc a b) (v₁ x₀) := by
      rwa [hv₁_x₀]
    have hcomp := hftc'.comp x₀ hv₁_deriv hv₁_mem
    have heq_val : -g₀ v₀ * (-1 / (1 - d)) = g₀ v₀ / (1 - d) := by
      have h1d : 1 - d ≠ 0 := by linarith
      field_simp [h1d]
    rw [← heq_val]
    exact hcomp
  have hsecond : HasDerivWithinAt
      (fun x => ∫ v in v₁ x..v₀, (max (h v - y - x) 0 - g₀ v)) 0 S x₀ := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hbound : ∀ᶠ x in 𝓝[S \ {x₀}] x₀,
        ‖slope (fun x => ∫ v in v₁ x..v₀, (max (h v - y - x) 0 - g₀ v)) x₀ x‖ ≤ |v₀ - v₁ x| := by
      filter_upwards [self_mem_nhdsWithin] with x ⟨hxS, hne⟩
      have hzero : ∫ v in v₁ x₀..v₀, (max (h v - y - x₀) 0 - g₀ v) = 0 := by
        rw [hv₁_x₀]; simp
      rw [slope_def_field, hzero, sub_zero, Real.norm_eq_abs, abs_div]
      have hxnz : 0 < |x - x₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
      rw [div_le_iff₀ hxnz]
      have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := v₁ x) (b := v₀)
        (f := fun v => max (h v - y - x) 0 - g₀ v) (C := |x - x₀|) (fun v _ => by
          rw [Real.norm_eq_abs]
          have hlip := max_zero_lipschitz (h v - y - x) (h v - y - x₀)
          have hsub : h v - y - x - (h v - y - x₀) = -(x - x₀) := by ring
          rw [hsub, abs_neg] at hlip
          exact hlip)
      rw [Real.norm_eq_abs] at hnorm_le
      linarith
    have hlim : Tendsto (fun x => |v₀ - v₁ x|) (𝓝[S \ {x₀}] x₀) (𝓝 0) := by
      have hv_cont : Tendsto v₁ (𝓝[S \ {x₀}] x₀) (𝓝 v₀) := by
        rw [← hv₁_x₀]
        exact hv₁_deriv.continuousWithinAt.mono sdiff_subset
      have := (tendsto_const_nhds (x := v₀).sub hv_cont).abs
      simpa using this
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound hlim
  have hsum : HasDerivWithinAt
      (fun x => (∫ v in v₁ x..v₀, g₀ v) + ∫ v in v₁ x..v₀, (max (h v - y - x) 0 - g₀ v))
      (g₀ v₀ / (1 - d)) S x₀ := by
    have h0 := hfirst.add hsecond
    rw [add_zero] at h0
    exact h0
  refine hsum.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hxS
    have hx := hv₁_mem x hxS
    have hi1 : IntervalIntegrable (fun v => max (h v - y - x) 0) volume (v₁ x) v₀ :=
      intervalIntegrable_of_continuousOn_subset (continuousOn_max_sub hh y x) hx hv₀
    have hi2 : IntervalIntegrable g₀ volume (v₁ x) v₀ :=
      intervalIntegrable_of_continuousOn_subset hg₀_cont hx hv₀
    rw [← intervalIntegral.integral_add hi2 (hi1.sub hi2)]
    congr 1; funext v; ring
  · rw [hv₁_x₀]; simp

end OMA.P_mo_257494_c2

theorem OMA.solution : type_of% @OMA.S_mo_257494_c2.main := by
  open MeasureTheory Set Filter Topology OMA.S_mo_257494_c2 OMA.P_mo_257494_c2 in
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Clause 1: interior Leibniz derivative formula
    intro a b y x₀ v₀ d h hab hy hv₀ hh hmono hcut₀ hd hd1 hnull
    have hv₀_cc : v₀ ∈ Icc a b := Ioo_subset_Icc_self hv₀
    obtain ⟨v₁, hv₁_x₀, hv₁_spec, hv₁_cont, hv₁_deriv⟩ :=
      cutoff_continuous_and_deriv hab hh hmono hv₀_cc hcut₀ hd hd1
    let φ : ℝ → ℝ := fun v => v - h v
    let S : Set ℝ := {x | -x ∈ Icc (φ a) (φ b)}
    have hS_nhds : S ∈ 𝓝 x₀ := by
      have hopen : Ioo (-(φ b)) (-(φ a)) ∈ 𝓝 x₀ := by
        refine Ioo_mem_nhds ?_ ?_
        · have := hmono hv₀_cc (right_mem_Icc.mpr hab.le) hv₀.2
          change v₀ - h v₀ < b - h b at this; linarith
        · have := hmono (left_mem_Icc.mpr hab.le) hv₀_cc hv₀.1
          change a - h a < v₀ - h v₀ at this; linarith
      refine mem_of_superset hopen fun x hx => ?_
      change -x ∈ Icc (φ a) (φ b)
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hv₁_deriv_at : HasDerivAt v₁ (-1 / (1 - d)) x₀ :=
      hv₁_deriv.hasDerivAt hS_nhds
    have hmoving : HasDerivAt (fun x => ∫ v in v₁ x..v₀, max (h v - y - x) 0)
        (max (h v₀ - y - x₀) 0 / (1 - d)) x₀ :=
      (moving_term_hasDerivWithinAt hh hv₀_cc hv₁_x₀ (fun x hx => (hv₁_spec x hx).1) hv₁_deriv hd1).hasDerivAt hS_nhds
    have hnull' : volume {v ∈ Icc v₀ b | h v = y + x₀} = 0 :=
      measure_mono_null (t := {v ∈ Icc a b | h v = y + x₀}) (fun v ⟨hv, heq⟩ => ⟨⟨hv₀_cc.1.trans hv.1, hv.2⟩, heq⟩) hnull
    have hfixed : HasDerivAt (fun x => ∫ v in v₀..b, max (h v - y - x) 0)
        (-∫ v in v₀..b, if y + x₀ < h v then (1 : ℝ) else 0) x₀ :=
      fixed_integral_hasDerivAt hv₀_cc.2 (hh.mono (Icc_subset_Icc_left hv₀_cc.1)) hnull'
    have hsum := hmoving.add hfixed
    rw [← sub_eq_add_neg] at hsum
    refine hsum.congr_of_eventuallyEq ?_
    filter_upwards [hS_nhds] with x hxS
    obtain ⟨hm, hcut⟩ := hv₁_spec x hxS
    rw [fgen_eq_split hm hh hmono hcut]
    have hi1 : IntervalIntegrable (fun v => max (h v - y - x) 0) volume (v₁ x) v₀ :=
      intervalIntegrable_of_continuousOn_subset (continuousOn_max_sub hh y x) hm hv₀_cc
    have hi2 : IntervalIntegrable (fun v => max (h v - y - x) 0) volume v₀ b :=
      intervalIntegrable_of_continuousOn_subset (continuousOn_max_sub hh y x) hv₀_cc (right_mem_Icc.mpr hab.le)
    exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  · -- Clause 2: continuity criterion
    intro a b y x₀ h hab hy hh hnull
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
    let C : ℝ := max M 0 + |y| + |x₀| + 1
    have hC0 : 0 ≤ C := by positivity
    rw [ContinuousAt]
    have hf_eq : Fgen a b y h = fun x =>
        ∫ v in Ioc a b, (if 0 ≤ v + x - h v then max (h v - y - x) 0 else 0) := by
      funext x; exact intervalIntegral.integral_of_le hab
    rw [hf_eq]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun x => ?_
      have hmax_meas : AEStronglyMeasurable (fun v => max (h v - y - x) 0) (volume.restrict (Ioc a b)) :=
        ((((hh.sub continuousOn_const).sub continuousOn_const).sup continuousOn_const).mono
          Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      have hS : NullMeasurableSet {v | 0 ≤ v + x - h v} (volume.restrict (Ioc a b)) := by
        have hm : AEMeasurable (fun v => v + x - h v) (volume.restrict (Ioc a b)) :=
          (((continuousOn_id.add continuousOn_const).sub hh).mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc
        exact hm.nullMeasurable measurableSet_Ici
      refine (hmax_meas.indicator₀ hS).congr (ae_of_all _ fun v => ?_)
      simp [Set.indicator_apply]
    · filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
      rw [Metric.mem_ball, Real.dist_eq] at hx
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun v hv => ?_)
      have hhv : |h v| ≤ M := by simpa [Real.norm_eq_abs] using hM v (Ioc_subset_Icc_self hv)
      rw [Real.norm_eq_abs]
      split_ifs
      · rw [abs_of_nonneg (le_max_right _ _)]
        have : h v - y - x ≤ C := by
          have h1 := (abs_lt.mp hx).1
          dsimp only [C]
          linarith [(abs_le.mp hhv).2, neg_abs_le y, neg_abs_le x₀, le_max_left M 0]
        exact max_le this hC0
      · simpa using hC0
    · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
    · have hne_ae : ∀ᵐ v ∂(volume.restrict (Ioc a b)), v + x₀ - h v ≠ 0 := by
        rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc]
        exact measure_mono_null (t := {v ∈ Icc a b | v + x₀ - h v = 0}) (fun v ⟨h1, h2⟩ => ⟨Ioc_subset_Icc_self h2, not_not.mp h1⟩) hnull
      filter_upwards [hne_ae] with v hv
      by_cases hpos : 0 < v + x₀ - h v
      · rw [if_pos hpos.le]
        have hcont_m : Tendsto (fun x => max (h v - y - x) 0) (𝓝 x₀) (𝓝 (max (h v - y - x₀) 0)) :=
          ((continuous_const.sub continuous_id).max continuous_const).continuousAt
        refine hcont_m.congr' ?_
        filter_upwards [Metric.ball_mem_nhds x₀ hpos] with x hx
        rw [Metric.mem_ball, Real.dist_eq] at hx
        exact (if_pos (by linarith [(abs_lt.mp hx).1])).symm
      · have hneg : v + x₀ - h v < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hv
        rw [if_neg (not_le_of_gt hneg)]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Metric.ball_mem_nhds x₀ (by linarith : 0 < -(v + x₀ - h v))] with x hx
        rw [Metric.mem_ball, Real.dist_eq] at hx
        exact (if_neg (by linarith [(abs_lt.mp hx).2])).symm
  · -- Clause 3: finite kink at boundary x₀ = h a - a
    intro a b y d h hab hy hya hh hmono hd hd1 hnull x₀ I
    have ha_cc : a ∈ Icc a b := left_mem_Icc.mpr hab.le
    have hcut₀ : a - h a = -x₀ := by dsimp [x₀]; ring
    obtain ⟨v₁, hv₁_x₀, hv₁_spec, hv₁_cont, hv₁_deriv⟩ :=
      cutoff_continuous_and_deriv hab hh hmono ha_cc hcut₀ hd hd1
    let φ : ℝ → ℝ := fun v => v - h v
    let S : Set ℝ := {x | -x ∈ Icc (φ a) (φ b)}
    have hleft_nhds : S ∈ 𝓝[≤] x₀ := by
      have hgap : φ a < φ b := hmono ha_cc (right_mem_Icc.mpr hab.le) hab
      have hopen : Ioo (-(φ b)) (x₀ + 1) ∈ 𝓝 x₀ :=
        Ioo_mem_nhds (by change -(b - h b) < h a - a; change a - h a < b - h b at hgap; linarith) (by linarith)
      filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with x hx hle
      change -x ∈ Icc (φ a) (φ b)
      have hle' : x ≤ h a - a := hle
      exact ⟨by change a - h a ≤ -x; linarith, by linarith [hx.1]⟩
    have hfixed : HasDerivAt (fun x => ∫ v in a..b, max (h v - y - x) 0) (-I) x₀ :=
      fixed_integral_hasDerivAt hab.le hh hnull
    have hmoving_left : HasDerivWithinAt (fun x => ∫ v in v₁ x..a, max (h v - y - x) 0)
        (max (h a - y - x₀) 0 / (1 - d)) (Iic x₀) x₀ := by
      have hmS := moving_term_hasDerivWithinAt (y := y) hh ha_cc hv₁_x₀ (fun x hx => (hv₁_spec x hx).1) hv₁_deriv hd1
      exact hmS.mono_of_mem_nhdsWithin hleft_nhds
    have hmax_a : max (h a - y - x₀) 0 = a - y := by
      have : h a - y - x₀ = a - y := by dsimp [x₀]; ring
      rw [this, max_eq_left (by linarith)]
    rw [hmax_a] at hmoving_left
    have hleft : HasDerivWithinAt (Fgen a b y h) ((a - y) / (1 - d) - I) (Iic x₀) x₀ := by
      have hsum := hmoving_left.add hfixed.hasDerivWithinAt
      rw [← sub_eq_add_neg] at hsum
      refine hsum.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [hleft_nhds] with x hxS
        obtain ⟨hm, hcut⟩ := hv₁_spec x hxS
        rw [fgen_eq_split hm hh hmono hcut]
        have hi1 : IntervalIntegrable (fun v => max (h v - y - x) 0) volume (v₁ x) a :=
          intervalIntegrable_of_continuousOn_subset (continuousOn_max_sub hh y x) hm ha_cc
        have hi2 : IntervalIntegrable (fun v => max (h v - y - x) 0) volume a b :=
          intervalIntegrable_of_continuousOn_subset (continuousOn_max_sub hh y x) ha_cc (right_mem_Icc.mpr hab.le)
        exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
      · rw [fgen_eq_split ha_cc hh hmono hcut₀]; dsimp only [Pi.add_apply]; rw [hv₁_x₀]; simp
    have hright_eq : ∀ x ∈ Ici x₀, Fgen a b y h x = ∫ v in a..b, max (h v - y - x) 0 := by
      intro x hx
      unfold Fgen
      rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
      have hmono_v : a - h a ≤ v - h v := hmono.monotoneOn ha_cc (Ioc_subset_Icc_self hv) hv.1.le
      have hx' : h a - a ≤ x := hx
      exact if_pos (by linarith)
    have hright : HasDerivWithinAt (Fgen a b y h) (-I) (Ici x₀) x₀ :=
      hfixed.hasDerivWithinAt.congr hright_eq (hright_eq x₀ self_mem_Ici)
    have hcont_at : ContinuousAt (Fgen a b y h) x₀ :=
      continuousAt_iff_continuous_left'_right'.mpr
        ⟨(hleft.continuousWithinAt.mono Iio_subset_Iic_self),
         (hright.continuousWithinAt.mono Ioi_subset_Ici_self)⟩
    have hnot_diff : ¬ DifferentiableAt ℝ (Fgen a b y h) x₀ := by
      intro hdiff
      have hL : deriv (Fgen a b y h) x₀ = (a - y) / (1 - d) - I := by
        rw [← hdiff.hasDerivAt.deriv, ← (hdiff.hasDerivAt.hasDerivWithinAt (s := Iic x₀)).derivWithin (uniqueDiffWithinAt_Iic x₀),
            hleft.derivWithin (uniqueDiffWithinAt_Iic x₀)]
      have hR : deriv (Fgen a b y h) x₀ = -I := by
        rw [← hdiff.hasDerivAt.deriv, ← (hdiff.hasDerivAt.hasDerivWithinAt (s := Ici x₀)).derivWithin (uniqueDiffWithinAt_Ici x₀),
            hright.derivWithin (uniqueDiffWithinAt_Ici x₀)]
      have hpos : 0 < (a - y) / (1 - d) := div_pos (by linarith) (by linarith)
      linarith
    exact ⟨hleft, hright, hcont_at, hnot_diff⟩
  · -- Clause 4: general flat-cutoff jump formula
    intro a b y c hab hy
    have hlt : ∀ x : ℝ, x < c → Fgen a b y (fun v => v + c) x = 0 := by
      intro x hx
      unfold Fgen
      have heq : (fun v : ℝ => if 0 ≤ v + x - (v + c) then max (v + c - y - x) 0 else 0) = fun _ => 0 := by
        funext v; exact if_neg (by linarith)
      rw [heq]; simp
    have hge : ∀ x : ℝ, c ≤ x → Fgen a b y (fun v => v + c) x = ∫ v in a..b, max (v + c - y - x) 0 := by
      intro x hx
      unfold Fgen
      have heq : (fun v : ℝ => if 0 ≤ v + x - (v + c) then max (v + c - y - x) 0 else 0) =
          fun v => max (v + c - y - x) 0 := by
        funext v; exact if_pos (by linarith)
      rw [heq]
    have htend : Tendsto (Fgen a b y (fun v => v + c)) (𝓝[>] c) (𝓝 (∫ v in a..b, max (v - y) 0)) := by
      have hfix := fixed_integral_hasDerivAt hab (h := fun v => v + c) (y := y) (x₀ := c)
        (continuousOn_id.add continuousOn_const) (by
          refine measure_mono_null (t := {y}) (fun v ⟨_, heq⟩ => ?_) Real.volume_singleton
          change v = y; linarith)
      have hcont := hfix.continuousAt
      have heq_val : (∫ v in a..b, max (v + c - y - c) 0) = ∫ v in a..b, max (v - y) 0 := by
        congr 1; funext v; congr 1; ring
      rw [← heq_val]
      refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hge x (le_of_lt hx)).symm
    have hjump : a < b → y < b →
        0 < ∫ v in a..b, max (v - y) 0 ∧ ¬ ContinuousAt (Fgen a b y (fun v => v + c)) c := by
      intro hab' hyb
      have hm_pos : 0 < ∫ v in a..b, max (v - y) 0 := by
        let p : ℝ := max a y
        have hpb : p < b := max_lt hab' hyb
        have h1 : ∫ v in a..b, max (v - y) 0 =
            (∫ v in a..p, max (v - y) 0) + ∫ v in p..b, max (v - y) 0 := by
          have hc : ContinuousOn (fun v => max (v - y) 0) (Icc a b) :=
            fun v _ => (continuousWithinAt_id.sub continuousWithinAt_const).max continuousWithinAt_const
          exact (intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_of_continuousOn_subset hc (left_mem_Icc.mpr hab) ⟨le_max_left _ _, hpb.le⟩)
            (intervalIntegrable_of_continuousOn_subset hc ⟨le_max_left _ _, hpb.le⟩ (right_mem_Icc.mpr hab))).symm
        have hnonneg : 0 ≤ ∫ v in a..p, max (v - y) 0 :=
          intervalIntegral.integral_nonneg (le_max_left _ _) fun v _ => le_max_right _ _
        have hmid_pos : 0 < ∫ v in p..b, max (v - y) 0 := by
          let m : ℝ := (p + b) / 2
          have hpm : p < m := by dsimp [m]; linarith
          have hmb : m < b := by dsimp [m]; linarith
          have hc : ContinuousOn (fun v => max (v - y) 0) (Icc p b) :=
            fun v _ => (continuousWithinAt_id.sub continuousWithinAt_const).max continuousWithinAt_const
          have hsp : ∫ v in p..b, max (v - y) 0 =
              (∫ v in p..m, max (v - y) 0) + ∫ v in m..b, max (v - y) 0 :=
            (intervalIntegral.integral_add_adjacent_intervals
              (intervalIntegrable_of_continuousOn_subset hc (left_mem_Icc.mpr hpb.le) ⟨hpm.le, hmb.le⟩)
              (intervalIntegrable_of_continuousOn_subset hc ⟨hpm.le, hmb.le⟩ (right_mem_Icc.mpr hpb.le))).symm
          have hnn1 : 0 ≤ ∫ v in p..m, max (v - y) 0 :=
            intervalIntegral.integral_nonneg hpm.le fun v _ => le_max_right _ _
          have hlb : (m - y) * (b - m) ≤ ∫ v in m..b, max (v - y) 0 := by
            have := intervalIntegral.integral_mono_on hmb.le intervalIntegrable_const
              (intervalIntegrable_of_continuousOn_subset hc ⟨hpm.le, hmb.le⟩ (right_mem_Icc.mpr hpb.le)) (fun v hv => le_trans (by linarith [hv.1] : m - y ≤ v - y) (le_max_left _ _))
            simp only [intervalIntegral.integral_const, smul_eq_mul] at this; linarith
          have hprod : 0 < (m - y) * (b - m) := mul_pos (by linarith [le_max_right a y]) (by linarith)
          linarith
        linarith
      refine ⟨hm_pos, ?_⟩
      intro hcont
      have hleft_lim : Tendsto (Fgen a b y (fun v => v + c)) (𝓝[<] c) (𝓝 0) :=
        tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with x hx; exact (hlt x hx).symm)
      have hFc_zero : Fgen a b y (fun v => v + c) c = 0 :=
        tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) hleft_lim
      have hFc_pos : Fgen a b y (fun v => v + c) c = ∫ v in a..b, max (v - y) 0 :=
        tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) htend
      linarith
    exact ⟨hlt, hge, htend, hjump⟩
  · -- Clause 5: parent mo-257494 preserved verbatim
    have hlt : ∀ x : ℝ, x < 0 → F x = 0 := by
      intro x hx
      unfold F
      have heq : (fun v : ℝ => if 0 ≤ v + x - v then max (v - 1 / 4 - x) 0 else 0) = fun _ => 0 := by
        funext v; exact if_neg (by linarith)
      rw [heq]; simp
    have hmid : ∀ x : ℝ, 0 ≤ x → x ≤ 3 / 4 → F x = (3 / 4 - x) ^ 2 / 2 := by
      intro x hx0 hx1
      unfold F
      have hpos : ∀ v : ℝ, (if 0 ≤ v + x - v then max (v - 1 / 4 - x) 0 else 0) = max (v - (1 / 4 + x)) 0 := by
        intro v; rw [if_pos (by linarith)]; congr 1; ring
      simp_rw [hpos]
      have hc : ContinuousOn (fun v => max (v - (1 / 4 + x)) 0) (Icc 0 1) :=
        fun v _ => (continuousWithinAt_id.sub continuousWithinAt_const).max continuousWithinAt_const
      let p : ℝ := 1 / 4 + x
      have hp0 : 0 ≤ p := by dsimp [p]; linarith
      have hp1 : p ≤ 1 := by dsimp [p]; linarith
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_continuousOn_subset hc (left_mem_Icc.mpr (by norm_num)) ⟨hp0, hp1⟩)
        (intervalIntegrable_of_continuousOn_subset hc ⟨hp0, hp1⟩ (right_mem_Icc.mpr (by norm_num)))]
      have hzero : ∫ v in (0 : ℝ)..p, max (v - p) 0 = 0 := by
        rw [intervalIntegral.integral_of_le hp0]
        refine setIntegral_eq_zero_of_forall_eq_zero fun v hv => max_eq_right (by linarith [hv.2])
      have hlin : ∫ v in p..1, max (v - p) 0 = ∫ v in p..1, (v - p) := by
        rw [intervalIntegral.integral_of_le hp1, intervalIntegral.integral_of_le hp1]
        exact setIntegral_congr_fun measurableSet_Ioc fun v hv => max_eq_left (by linarith [hv.1])
      rw [hzero, zero_add, hlin]
      have hanti : ∀ v ∈ Set.uIcc p 1, HasDerivAt (fun t => (t - p) ^ 2 / 2) (v - p) v := by
        intro v _
        have := (((hasDerivAt_id v).sub_const p).pow 2).div_const 2
        simpa [show (2 : ℝ) * (v - p) ^ 1 * 1 / 2 = v - p by ring] using this
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti
        ((continuous_id.sub continuous_const).intervalIntegrable p 1)]
      dsimp only [p]
      ring
    have hdisc : ¬ ContinuousAt F 0 := by
      intro hcont
      have hL : Tendsto F (𝓝[<] 0) (𝓝 0) :=
        tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with x hx; exact (hlt x hx).symm)
      have h0 : F 0 = 9 / 32 := by rw [hmid 0 le_rfl (by norm_num)]; norm_num
      have hzero : F 0 = 0 := tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) hL
      linarith
    exact ⟨hlt, hmid, hdisc⟩
