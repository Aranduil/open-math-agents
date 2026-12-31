import OMAStatements.S_mo_392409_c2
import Mathlib

namespace OMA.P_mo_392409_c2
open OMA.S_mo_392409_c2 MeasureTheory ProbabilityTheory Set Filter Topology unitInterval

/-- For a level strictly between 0 and 1, the lower quantile is at most `t` exactly when the
level is at most the distribution function at `t`. -/
lemma lowerQuantile_le_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : I)
    (h0 : 0 < (v : ℝ)) (h1 : (v : ℝ) < 1) (t : ℝ) :
    lowerQuantile μ v ≤ t ↔ (v : ℝ) ≤ cdf μ t := by
  set S : Set ℝ := {y : ℝ | (v : ℝ) ≤ cdf μ y} with hS
  have hq : lowerQuantile μ v = sInf S := by simp [lowerQuantile, h0, h1, hS]
  have hne : S.Nonempty := by
    have : ∀ᶠ y in atTop, (v : ℝ) < cdf μ y :=
      (tendsto_cdf_atTop μ).eventually (lt_mem_nhds h1)
    obtain ⟨y, hy⟩ := this.exists
    exact ⟨y, hy.le⟩
  have hbdd : BddBelow S := by
    have : ∀ᶠ y in atBot, cdf μ y < (v : ℝ) :=
      (tendsto_cdf_atBot μ).eventually (gt_mem_nhds h0)
    obtain ⟨y0, hy0⟩ := this.exists_forall_of_atBot
    refine ⟨y0, fun s hs => ?_⟩
    by_contra hlt
    push Not at hlt
    exact absurd hs (not_le.mpr (hy0 s hlt.le))
  rw [hq]
  constructor
  · intro ht
    have hF : (v : ℝ) ≤ cdf μ (sInf S) := by
      have hc : Tendsto (cdf μ) (𝓝[>] (sInf S)) (𝓝 (cdf μ (sInf S))) :=
        ((cdf μ).right_continuous (sInf S)).mono Ioi_subset_Ici_self
      refine ge_of_tendsto hc ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      obtain ⟨s, hs, hsz⟩ := exists_lt_of_csInf_lt hne hz
      exact hs.trans (monotone_cdf μ hsz.le)
    exact hF.trans (monotone_cdf μ ht)
  · intro ht
    exact csInf_le hbdd ht

lemma volume_singleton_I (x : I) : (volume : Measure I) {x} = 0 := by
  rw [← Icc_self, unitInterval.volume_Icc]; simp

/-- The lower quantile, as a function of the level, is measurable. -/
lemma measurable_lowerQuantile_joint {β : Type*} [MeasurableSpace β] (L : β → Measure ℝ)
    [∀ b, IsProbabilityMeasure (L b)] (hL : ∀ y : ℝ, Measurable fun b => cdf (L b) y) :
    Measurable fun p : β × I => lowerQuantile (L p.1) p.2 := by
  refine measurable_of_Iic fun t => ?_
  have he : (fun p : β × I => lowerQuantile (L p.1) p.2) ⁻¹' Iic t =
      ({p : β × I | 0 < (p.2 : ℝ)} ∩ {p | (p.2 : ℝ) < 1} ∩ {p | (p.2 : ℝ) ≤ cdf (L p.1) t}) ∪
      (({p : β × I | 0 < (p.2 : ℝ)} ∩ {p | (p.2 : ℝ) < 1})ᶜ ∩ {_p | (0 : ℝ) ≤ t}) := by
    ext ⟨b, v⟩
    simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_setOf_eq, mem_compl_iff]
    by_cases hv : 0 < (v : ℝ) ∧ (v : ℝ) < 1
    · rw [lowerQuantile_le_iff (L b) v hv.1 hv.2 t]
      tauto
    · have : lowerQuantile (L b) v = 0 := by rw [lowerQuantile, if_neg hv]
      rw [this]
      tauto
  rw [he]
  have hc : Measurable fun p : β × I => (p.2 : ℝ) := measurable_subtype_coe.comp measurable_snd
  refine MeasurableSet.union (MeasurableSet.inter (MeasurableSet.inter ?_ ?_) ?_)
    (MeasurableSet.inter (MeasurableSet.compl (MeasurableSet.inter ?_ ?_)) ?_)
  · exact measurableSet_lt measurable_const hc
  · exact measurableSet_lt hc measurable_const
  · exact measurableSet_le hc ((hL t).comp measurable_fst)
  · exact measurableSet_lt measurable_const hc
  · exact measurableSet_lt hc measurable_const
  · exact MeasurableSet.const _

/-- The image of the uniform law by the lower quantile of `μ` is `μ`. -/
lemma map_lowerQuantile (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hm : Measurable (lowerQuantile μ)) :
    (volume : Measure I).map (lowerQuantile μ) = μ := by
  have : IsProbabilityMeasure ((volume : Measure I).map (lowerQuantile μ)) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply hm measurableSet_Iic, ← ofReal_cdf μ t]
  set c : I := ⟨cdf μ t, cdf_nonneg μ t, cdf_le_one μ t⟩ with hc
  have hE : (volume : Measure I) ({0} ∪ {1}) = 0 := by
    refine le_antisymm ((measure_union_le _ _).trans ?_) bot_le
    simp
  have h1 : lowerQuantile μ ⁻¹' Iic t ⊆ Iic c ∪ ({0} ∪ {1}) := by
    intro v hv
    simp only [mem_preimage, mem_Iic] at hv
    by_cases h : 0 < (v : ℝ) ∧ (v : ℝ) < 1
    · left
      rw [lowerQuantile_le_iff μ v h.1 h.2] at hv
      show v ≤ c
      exact hv
    · right
      rcases not_and_or.mp h with h' | h'
      · left; ext; simp only [Set.Icc.coe_zero]; linarith [v.2.1, not_lt.mp h']
      · right; ext; simp only [Set.Icc.coe_one]; linarith [v.2.2, not_lt.mp h']
  have h2 : Iic c ⊆ lowerQuantile μ ⁻¹' Iic t ∪ ({0} ∪ {1}) := by
    intro v hv
    by_cases h : 0 < (v : ℝ) ∧ (v : ℝ) < 1
    · left
      simp only [mem_preimage, mem_Iic]
      rw [lowerQuantile_le_iff μ v h.1 h.2]
      exact hv
    · right
      rcases not_and_or.mp h with h' | h'
      · left; ext; simp only [Set.Icc.coe_zero]; linarith [v.2.1, not_lt.mp h']
      · right; ext; simp only [Set.Icc.coe_one]; linarith [v.2.2, not_lt.mp h']
  have hI : (volume : Measure I) (Iic c) = ENNReal.ofReal (cdf μ t) := by
    rw [unitInterval.volume_Iic]
  apply le_antisymm
  · calc _ ≤ (volume : Measure I) (Iic c ∪ ({0} ∪ {1})) := measure_mono h1
      _ ≤ _ := measure_union_le _ _
      _ = _ := by rw [hE, add_zero, hI]
  · calc ENNReal.ofReal (cdf μ t) = (volume : Measure I) (Iic c) := hI.symm
      _ ≤ _ := measure_mono h2
      _ ≤ _ := measure_union_le _ _
      _ = _ := by rw [hE, add_zero]


section construction

variable (law : ℝ → ProbabilityMeasure ℝ) (α : ℝ) (a : ℕ → ℝ) (x₁ : ℝ)

/-- The iterates of the construction. -/
noncomputable def Xs : ℕ → (ℕ → I) → ℝ
  | 0 => fun _ => x₁
  | n + 1 => fun u => Xs n u + a n * (α - lowerQuantile (law (Xs n u) : Measure ℝ) (u n))

/-- The draws of the construction. -/
noncomputable def Ys (n : ℕ) (u : ℕ → I) : ℝ :=
  lowerQuantile (law (Xs law α a x₁ n u) : Measure ℝ) (u n)

lemma Xs_dep (n : ℕ) (u u' : ℕ → I) (h : ∀ i < n, u i = u' i) :
    Xs law α a x₁ n u = Xs law α a x₁ n u' := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e := ih (fun i hi => h i (by omega))
    simp only [Xs]
    rw [e, h n (by omega)]

variable {law}

lemma measurable_Xs (hL : ∀ y : ℝ, Measurable fun x : ℝ => cdf (law x : Measure ℝ) y) (n : ℕ) :
    Measurable (Xs law α a x₁ n) := by
  have hq := measurable_lowerQuantile_joint (fun x : ℝ => (law x : Measure ℝ)) hL
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have h2 : Measurable fun u : ℕ → I => lowerQuantile (law (Xs law α a x₁ n u) : Measure ℝ) (u n) :=
      hq.comp (ih.prodMk (measurable_pi_apply n))
    exact ih.add (measurable_const.mul (measurable_const.sub h2))

lemma measurable_Ys (hL : ∀ y : ℝ, Measurable fun x : ℝ => cdf (law x : Measure ℝ) y) (n : ℕ) :
    Measurable (Ys law α a x₁ n) :=
  (measurable_lowerQuantile_joint (fun x : ℝ => (law x : Measure ℝ)) hL).comp
    ((measurable_Xs α a x₁ hL n).prodMk (measurable_pi_apply n))

end construction

/-- A function of the levels below `n` is independent of the level `n`. -/
lemma map_pair_levels {β : Type*} [MeasurableSpace β] (n : ℕ) (Z : (ℕ → I) → β)
    (hZ : Measurable Z) (hdep : ∀ u u' : ℕ → I, (∀ i < n, u i = u' i) → Z u = Z u') :
    levels.map (fun u => (Z u, u n)) = (levels.map Z).prod (volume : Measure I) := by
  let ext : (Finset.range n → I) → (ℕ → I) := fun w i =>
    if h : i ∈ Finset.range n then w ⟨i, h⟩ else 0
  have hext : Measurable ext := by
    refine measurable_pi_lambda _ fun i => ?_
    by_cases h : i ∈ Finset.range n
    · simp only [ext, dif_pos h]; exact measurable_pi_apply _
    · simp only [ext, dif_neg h]; exact measurable_const
  let G : (Finset.range n → I) → β := fun w => Z (ext w)
  have hG : Measurable G := hZ.comp hext
  have hZG : Z = G ∘ (fun u (i : Finset.range n) => u i) := by
    funext u
    refine hdep _ _ fun i hi => ?_
    have hm : i ∈ Finset.range n := Finset.mem_range.mpr hi
    show u i = ext (fun j : Finset.range n => u j) i
    simp only [ext, dif_pos hm]
  have hind : iIndepFun (fun i (ω : ℕ → I) => ω i) levels :=
    iIndepFun_infinitePi (P := fun _ : ℕ => (volume : Measure I)) (X := fun _ ω => ω)
      (fun _ => measurable_id)
  have h2 := (hind.indepFun_finset (Finset.range n) {n} (by simp)
    (fun i => measurable_pi_apply i)).comp hG
    (measurable_pi_apply (⟨n, Finset.mem_singleton_self n⟩ : ({n} : Finset ℕ)))
  have h3 : (fun ω : ℕ → I => (fun i : ({n} : Finset ℕ) => ω i) ⟨n, Finset.mem_singleton_self n⟩)
      = fun ω => ω n := rfl
  rw [← hZG, Function.comp_def, h3] at h2
  rw [(indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable
    (measurable_pi_apply n).aemeasurable).mp h2]
  congr 1
  exact Measure.infinitePi_map_eval _ n


/-- The conditional law of the draw at step `n`, given any function `Z` of the levels below
`n` that determines the iterate `Xₙ` through `φ`, is the law at `φ`. -/
lemma condDistrib_Ys {law : ℝ → ProbabilityMeasure ℝ} (α : ℝ) (a : ℕ → ℝ) (x₁ : ℝ)
    (hL : ∀ y : ℝ, Measurable fun x : ℝ => cdf (law x : Measure ℝ) y)
    {β : Type*} [MeasurableSpace β] (n : ℕ) (Z : (ℕ → I) → β)
    (hZ : Measurable Z) (hdep : ∀ u u' : ℕ → I, (∀ i < n, u i = u' i) → Z u = Z u')
    (φ : β → ℝ) (hφ : Measurable φ) (hX : ∀ u, Xs law α a x₁ n u = φ (Z u)) :
    ∀ᵐ z ∂(levels.map Z), condDistrib (Ys law α a x₁ n) Z levels z = (law (φ z) : Measure ℝ) := by
  obtain ⟨f, hfdef⟩ : ∃ f : β × I → ℝ,
      f = fun p => lowerQuantile (law (φ p.1) : Measure ℝ) p.2 := ⟨_, rfl⟩
  have hf : Measurable f := hfdef ▸
    measurable_lowerQuantile_joint (fun b => (law (φ b) : Measure ℝ)) (fun y => (hL y).comp hφ)
  have hsec : ∀ z, (fun v => f (z, v)) = lowerQuantile (law (φ z) : Measure ℝ) := by
    intro z; rw [hfdef]
  let κ : Kernel β ℝ :=
    Kernel.map (Kernel.deterministic id measurable_id ×ₖ Kernel.const β (volume : Measure I)) f
  have : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ hf
  have hκ1 : ∀ z, κ z = (volume : Measure I).map (fun v => f (z, v)) := by
    intro z
    simp only [κ]
    rw [Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.deterministic_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_map hf measurable_prodMk_left]
    rfl
  have hκ2 : ∀ z, κ z = (law (φ z) : Measure ℝ) := by
    intro z
    have hm : Measurable (lowerQuantile (law (φ z) : Measure ℝ)) :=
      hsec z ▸ hf.comp measurable_prodMk_left
    rw [hκ1 z, hsec z]
    exact map_lowerQuantile _ hm
  have hY : Measurable (Ys law α a x₁ n) := measurable_Ys α a x₁ hL n
  have hYf : ∀ u, Ys law α a x₁ n u = f (Z u, u n) := by
    intro u; rw [hfdef, Ys, hX u]
  obtain ⟨g, hg⟩ : ∃ g : β × I → β × ℝ, g = fun p => (p.1, f p) := ⟨_, rfl⟩
  have hgm : Measurable g := hg ▸ measurable_fst.prodMk hf
  have hjoint : levels.map (fun u => (Z u, Ys law α a x₁ n u)) = levels.map Z ⊗ₘ κ := by
    have e1 : (fun u => (Z u, Ys law α a x₁ n u)) = g ∘ (fun u => (Z u, u n)) := by
      funext u; rw [hg, Function.comp_apply, hYf u]
    rw [e1, ← Measure.map_map hgm (hZ.prodMk (measurable_pi_apply n)),
      map_pair_levels n Z hZ hdep]
    ext s hs
    rw [Measure.map_apply hgm hs, Measure.prod_apply (hgm hs), Measure.compProd_apply hs]
    refine lintegral_congr fun z => ?_
    have hm : Measurable fun v : I => f (z, v) := hf.comp measurable_prodMk_left
    rw [hκ1 z, Measure.map_apply hm (measurable_prodMk_left hs), hg]
    rfl
  filter_upwards [condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hZ hY hjoint] with z hz
  rw [hz, hκ2 z]

end OMA.P_mo_392409_c2

namespace OMA.P_mo_392409_c2
open OMA.S_mo_392409_c2 MeasureTheory ProbabilityTheory Set unitInterval

lemma remark_part : ∃ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∃ (P : Measure Ω) (F : MeasurableSpace Ω) (Z : Ω → ℝ),
        IsProbabilityMeasure P ∧ F ≤ m ∧ Measurable[F] Z ∧
          ¬ (∃ Y : Ω → ℝ, Integrable Y P ∧ (condExp F P Y =ᵐ[P] Z)) := by
  have hP : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Ioc 0 1)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  refine ⟨ℝ, inferInstance, (volume : Measure ℝ).restrict (Ioc 0 1), inferInstance,
    fun x => x⁻¹, hP, le_rfl, measurable_inv, ?_⟩
  rintro ⟨Y, -, hY⟩
  have hi : Integrable (fun x : ℝ => x⁻¹) ((volume : Measure ℝ).restrict (Ioc 0 1)) :=
    integrable_condExp.congr hY
  have hii : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hi
  rw [intervalIntegrable_inv_iff] at hii
  rcases hii with h | h
  · exact zero_ne_one h
  · exact h (by simp)

end OMA.P_mo_392409_c2

theorem OMA.solution : type_of% @OMA.S_mo_392409_c2.main := by
  refine ⟨fun M α law _ _ hL a _ x₁ => ?_, OMA.P_mo_392409_c2.remark_part⟩
  open OMA.P_mo_392409_c2 in
  refine ⟨Xs law α a x₁, Ys law α a x₁, measurable_Xs α a x₁ hL, measurable_Ys α a x₁ hL,
    fun _ => rfl, fun n u => ?_, fun n u => rfl, fun n => ?_, fun n => ?_⟩
  · show Xs law α a x₁ n u + _ - _ = _
    simp only [Ys]
    ring
  · exact condDistrib_Ys α a x₁ hL n (Xs law α a x₁ n) (measurable_Xs α a x₁ hL n)
      (Xs_dep law α a x₁ n) id measurable_id (fun _ => rfl)
  · refine condDistrib_Ys α a x₁ hL n _ ?_ ?_ (fun h : (Fin (n + 1) → ℝ) × (Fin n → ℝ) => h.1 (Fin.last n))
      ((measurable_pi_apply _).comp measurable_fst) (fun _ => rfl)
    · exact (measurable_pi_lambda _ fun i : Fin (n + 1) => measurable_Xs α a x₁ hL i).prodMk
        (measurable_pi_lambda _ fun i : Fin n => measurable_Ys α a x₁ hL i)
    · intro u u' h
      refine Prod.ext (funext fun i => Xs_dep law α a x₁ i u u' fun j hj => h j (by omega))
        (funext fun i => ?_)
      simp only [Ys]
      rw [Xs_dep law α a x₁ i u u' fun j hj => h j (by omega), h i i.2]
