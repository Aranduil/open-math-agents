import OMAStatements.S_arxiv_2501_01976

open MeasureTheory Filter Topology

namespace OMA.S_arxiv_2501_01976

lemma deriv_aux (α γ t : ℝ) (hγ : 0 < γ) (ht : 0 ≤ t) :
    HasDerivAt (cumulative α γ) (density α γ t) t := by
  have hpos : 0 < 1 + t / γ := by positivity
  have h1 : HasDerivAt (fun s : ℝ => 1 + s / γ) (1 / γ) t := by
    simpa using ((hasDerivAt_id t).div_const γ).const_add 1
  have h2 := h1.rpow_const (p := α) (Or.inl hpos.ne')
  have h3 := (h2.inv (by positivity)).const_sub 1
  have hf : cumulative α γ = fun x => 1 - (fun y => (1 + y / γ) ^ α)⁻¹ x := by
    ext s; simp [cumulative]
  rw [hf]
  refine h3.congr_deriv ?_
  unfold density
  have e1 : (1 + t / γ) ^ (1 + α) = (1 + t / γ) * (1 + t / γ) ^ α := by
    rw [Real.rpow_add hpos, Real.rpow_one]
  have e2 : (1 + t / γ) ^ (α - 1) = (1 + t / γ) ^ α / (1 + t / γ) := by
    rw [Real.rpow_sub hpos, Real.rpow_one]
  have hA : 0 < (1 + t / γ) ^ α := Real.rpow_pos_of_pos hpos α
  rw [e1, e2]
  generalize (1 + t / γ) ^ α = A at hA ⊢
  generalize 1 + t / γ = u at hpos ⊢
  field_simp

lemma tendsto_aux (α γ : ℝ) (hα : 0 < α) (hγ : 0 < γ) :
    Tendsto (cumulative α γ) atTop (𝓝 1) := by
  have h1 : Tendsto (fun s : ℝ => 1 + s / γ) atTop atTop := by
    apply tendsto_atTop_add_const_left
    exact Tendsto.atTop_div_const hγ tendsto_id
  have h2 := (tendsto_rpow_atTop hα).comp h1
  have h3 := h2.inv_tendsto_atTop
  have h4 := h3.const_sub (1 : ℝ)
  simp only [sub_zero] at h4
  unfold cumulative
  convert h4 using 2 with s
  simp [one_div]

end OMA.S_arxiv_2501_01976

open OMA.S_arxiv_2501_01976 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2501_01976.main := by
  intro α γ hα _ hγ
  have hd : ∀ x ∈ Set.Ici (0:ℝ), HasDerivAt (cumulative α γ) (density α γ x) x :=
    fun x hx => deriv_aux α γ x hγ hx
  have hnn : ∀ x ∈ Set.Ioi (0:ℝ), 0 ≤ density α γ x := by
    intro x hx
    have : 0 < 1 + x / γ := by have := le_of_lt (Set.mem_Ioi.mp hx); positivity
    unfold density
    exact div_nonneg (by positivity) (Real.rpow_nonneg this.le _)
  have h0 : cumulative α γ 0 = 0 := by simp [cumulative]
  refine ⟨h0, fun t ht => deriv_aux α γ t hγ ht.le, ?_, ?_⟩
  · exact integrableOn_Ioi_deriv_of_nonneg' hd hnn (tendsto_aux α γ hα hγ)
  · rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hnn (tendsto_aux α γ hα hγ), h0]
    simp
