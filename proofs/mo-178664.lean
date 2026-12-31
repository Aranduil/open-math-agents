import OMAStatements.S_mo_178664

open OMA.S_mo_178664
open MeasureTheory Filter Topology Set

theorem OMA.solution : type_of% @OMA.S_mo_178664.main := by
  classical
  intro Ω _ P _ T hT B hBc hBm X Y hXm hXc hXn hXs hYm hYc hYs hconv f
  let Z : ℕ → ℝ → Ω → ℝ := fun
    | 0 => Y
    | n + 1 => X n
  have hm (i : ℕ) : Measurable (fun p : ℝ × Ω => Z i p.1 p.2) := by
    cases i with
    | zero => exact hYm
    | succ n => exact hXm n
  have hs (i : ℕ) (ω : Ω) (t : ℝ) (ht : t ∉ Icc
      (sInf ((fun s => B s ω) '' Icc 0 T))
      (sSup ((fun s => B s ω) '' Icc 0 T))) : Z i t ω = 0 := by
    cases i with
    | zero => exact hYs ω t ht
    | succ n => exact hXs n ω t ht
  let U (i : ℕ) (ω : Ω) := f (∫ t, Z i t ω)
  let V (k i : ℕ) (ω : Ω) := f (∫ t in Icc (-((k : ℝ)+1)) ((k : ℝ)+1), Z i t ω)
  have meas (μ : Measure ℝ) [SFinite μ] (i : ℕ) :
      Measurable (fun ω => f (∫ t, Z i t ω ∂μ)) :=
    f.continuous.measurable.comp ((hm i).stronglyMeasurable.integral_prod_left' (μ := μ)).measurable
  have int (μ : Measure ℝ) [SFinite μ] (i : ℕ) :
      Integrable (fun ω => f (∫ t, Z i t ω ∂μ)) P :=
    (integrable_const ‖f‖).mono' (meas μ i).aestronglyMeasurable
      (ae_of_all _ fun ω => f.norm_coe_le_norm _)
  let A (k : ℕ) : Set Ω := ⋂ i : ℕ, {ω | U i ω = V k i ω}
  have hA (k : ℕ) : MeasurableSet (A k) :=
    MeasurableSet.iInter fun i => measurableSet_eq_fun (meas _ i) (meas _ i)
  have hev (ω : Ω) : ∀ᶠ k in atTop, ω ∈ A k := by
    obtain ⟨N, hN⟩ := exists_nat_gt (max
      (-sInf ((fun s => B s ω) '' Icc 0 T))
      (sSup ((fun s => B s ω) '' Icc 0 T)))
    filter_upwards [eventually_ge_atTop N] with k hk
    have hh : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    obtain ⟨hl,hr⟩ := max_lt_iff.mp hN
    apply mem_iInter.mpr
    intro i
    change U i ω = V k i ω
    unfold U V
    congr 1
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    apply hs i ω t
    intro ht'
    apply ht
    exact ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  let D (k : ℕ) : Ω → ℝ := (A k)ᶜ.indicator (fun _ => 2 * ‖f‖)
  have hD (k : ℕ) : Measurable (D k) := measurable_const.indicator (hA k).compl
  have hDN (k : ℕ) (ω : Ω) : ‖D k ω‖ ≤ 2 * ‖f‖ := by
    by_cases h : ω ∈ A k
    · simp [D, h]
    · simp [D, h, abs_of_nonneg (norm_nonneg f), Real.norm_eq_abs]
  have hDi (k : ℕ) : Integrable (D k) P := (integrable_const _).indicator (hA k).compl
  have hlim : Tendsto (fun k => ∫ ω, D k ω ∂P) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence
      (F := D) (f := fun _ => (0 : ℝ)) (μ := P) (fun _ => 2 * ‖f‖)
      (fun k => (hD k).aestronglyMeasurable) (integrable_const _)
      (fun k => ae_of_all _ (hDN k)) (ae_of_all _ fun ω => by
        apply tendsto_const_nhds.congr'
        filter_upwards [hev ω] with k hk
        simp [D, hk])
    simpa using h
  have herr (k i : ℕ) : dist (∫ ω, U i ω ∂P) (∫ ω, V k i ω ∂P) ≤ ∫ ω, D k ω ∂P := by
    rw [dist_eq_norm,← integral_sub (int _ i) (int _ i)]
    refine norm_integral_le_of_norm_le (hDi k) (ae_of_all _ fun ω => ?_)
    by_cases h : ω ∈ A k
    · have he : U i ω = V k i ω := mem_iInter.mp h i
      simp [D,h,U,V] at he ⊢
      rw [he,sub_self]
    · unfold D
      rw [indicator_of_mem (show ω ∈ (A k)ᶜ from h),two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _))
  change Tendsto (fun n : ℕ => ∫ ω, U (n+1) ω ∂P) atTop (𝓝 (∫ ω, U 0 ω ∂P))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨K,hK⟩ := (hlim.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))).exists
  have heK : (∫ ω, D K ω ∂P) < ε/3 := hK
  have hc : Tendsto (fun n : ℕ => ∫ ω, V K (n+1) ω ∂P) atTop
      (𝓝 (∫ ω, V K 0 ω ∂P)) := hconv _ (by positivity) f
  filter_upwards [Metric.tendsto_nhds.mp hc (ε/3) (by positivity)] with n hn
  refine lt_of_le_of_lt (dist_triangle4 _ (∫ ω, V K (n+1) ω ∂P) (∫ ω, V K 0 ω ∂P) _) ?_
  rw [dist_comm _ (∫ ω, U 0 ω ∂P)]
  linarith [herr K (n+1),herr K 0]
