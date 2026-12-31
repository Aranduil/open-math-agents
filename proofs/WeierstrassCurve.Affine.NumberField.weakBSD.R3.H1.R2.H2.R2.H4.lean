import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R2
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

open Filter Complex
open scoped Topology

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R2.H4 := by
  intro N η Λ F hp eq symm
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have lim : Tendsto ofReal (𝓝[≠] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (continuous_ofReal.tendsto 1).mono_left
        (nhdsWithin_le_nhds (s := ({(1 : ℝ)}ᶜ)))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using hx
  apply lim.frequently
  apply Filter.Eventually.frequently
  filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : (1:ℝ) < 3/2))] with x hx hy
  have e := symm x hx hy
  rw [eq x (by simpa using hx),eq (2-x) (by simp; linarith),
    cpow_def_of_ne_zero hn,cpow_def_of_ne_zero hn] at e
  rw [ofReal_log (by positivity),ofReal_natCast]
  apply mul_left_cancel₀ (exp_ne_zero (Complex.log (N:ℂ) * ((x-1/2) / 2)))
  rw [e,← mul_assoc,← mul_assoc,mul_left_comm _ η,← exp_add,
    show Complex.log (N:ℂ) * ((x-1/2) / 2) + Complex.log (N:ℂ) * (1-x) =
      Complex.log (N:ℂ) * ((2-x-1/2)/2) by ring]
