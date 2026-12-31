import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R2
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

open Filter Complex
open scoped Topology

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R2.H3 := by
  intro N d Λ F hp hΛ hF eq
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  let B (s : ℂ) := (N : ℂ) ^ ((s - 1/2) / 2) * F s
  have ha : AnalyticOnNhd ℂ B {s | 1 / 2 < s.re} := by
    have a : Differentiable ℂ (fun s : ℂ => (N : ℂ) ^ ((s - 1/2) / 2)) :=
      ((differentiable_id.sub_const _).div_const _).const_cpow (Or.inl hn)
    exact fun s hs => (a.analyticAt s).mul (hF s hs)
  have lim : Tendsto ofReal (𝓝[≠] (2 : ℝ)) (𝓝[≠] (2 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (continuous_ofReal.tendsto 2).mono_left
        (nhdsWithin_le_nhds (s := ({(2 : ℝ)}ᶜ)))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      change (x : ℂ) ≠ 2
      change x ≠ 2 at hx
      exact_mod_cast hx
  have h : Set.EqOn Λ B {s | 1 / 2 < s.re} := by
    refine hΛ.eqOn_of_preconnected_of_frequently_eq ha
      (convex_halfSpace_re_gt (1 / 2)).isPreconnected (z₀ := 2) (by norm_num) (lim.frequently ?_)
    apply Filter.Eventually.frequently
    filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (3:ℝ)/2 < 2))] with x hx
    have nz : Gammaℂ (x : ℂ) ≠ 0 := by
      rw [Gammaℂ_def]
      exact mul_ne_zero (by simp [Real.pi_ne_zero]) (Gamma_ne_zero_of_re_pos (by simpa using
        (show 0 < x by linarith)))
    unfold B
    rw [eq x hx,inv_pow]
    field_simp
  exact fun _ hs => h hs
