import OMAStatements.S_mo_257494
import Mathlib

open OMA.S_mo_257494 Filter Topology

namespace OMA.P_mo_257494

theorem F_neg (x : ℝ) (hx : x < 0) : F x = 0 := by
  unfold F
  have : ∀ v : ℝ, (if 0 ≤ v + x - v then max (v - 1 / 4 - x) 0 else 0) = 0 := by
    intro v
    rw [if_neg (by simp only [add_sub_cancel_left]; linarith)]
  simp only [this, intervalIntegral.integral_zero]

theorem F_mid (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 3 / 4) : F x = (3 / 4 - x) ^ 2 / 2 := by
  unfold F
  set c : ℝ := 1 / 4 + x with hc
  have hc0 : 0 ≤ c := by linarith
  have hc1 : c ≤ 1 := by linarith
  have hfun : ∀ v : ℝ, (if 0 ≤ v + x - v then max (v - 1 / 4 - x) 0 else 0) = max (v - c) 0 := by
    intro v
    rw [if_pos (by simp only [add_sub_cancel_left]; exact h0), hc]
    congr 1; ring
  simp only [hfun]
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun v : ℝ => max (v - c) 0) MeasureTheory.volume a b :=
    fun a b => (continuous_id.sub continuous_const).max continuous_const |>.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 c) (hint c 1)]
  have e1 : ∫ v in (0 : ℝ)..c, max (v - c) 0 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro v hv
      rw [Set.uIcc_of_le hc0] at hv
      simp only
      exact max_eq_right (by linarith [hv.2])
  have e2 : ∫ v in c..1, max (v - c) 0 = ∫ v in c..1, (v - c) := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [Set.uIcc_of_le hc1] at hv
    exact max_eq_left (by linarith [hv.1])
  rw [e1, e2, zero_add]
  have e3 : ∫ v in c..1, (v - c) = ∫ v in (c - c)..(1 - c), v :=
    intervalIntegral.integral_comp_sub_right (fun v => v) c
  rw [e3, integral_id, hc]
  ring

end OMA.P_mo_257494

open OMA.P_mo_257494 in
theorem OMA.solution : type_of% @OMA.S_mo_257494.main := by
  refine ⟨F_neg, F_mid, ?_⟩
  intro hcont
  have h0 : F 0 = 9 / 32 := by rw [F_mid 0 le_rfl (by norm_num)]; norm_num
  have ht : Tendsto F (𝓝[<] 0) (𝓝 (F 0)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
  have ht0 : Tendsto F (𝓝[<] 0) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (F_neg x hx).symm
  have := tendsto_nhds_unique ht ht0
  rw [h0] at this
  norm_num at this
