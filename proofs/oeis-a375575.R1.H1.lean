import OMAReductions.R_oeis_a375575_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a375575_R1.H1 := by
  intro hcore d hd
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N₀, hN₀⟩ := hcore d hd k
  refine ⟨N₀, fun N hN => ?_⟩
  have hbound := hN₀ N hN
  have hk_r : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  set C1 : ℝ := (((Finset.range N).filter (fun n => OMA.S_oeis_a375575.a n = (d : ℤ))).card : ℝ)
  set C2 : ℝ := (((Finset.range N).filter (fun n => OMA.S_oeis_a375575.a n ≠ -1)).card : ℝ)
  have hbound_r : ((k : ℝ) + 1) * |10 * C1 - C2| < 10 * C2 := by
    have h' := (Int.cast_lt (R := ℝ)).mpr hbound
    push_cast at h'
    simpa [C1, C2, one_mul] using h'
  have hC2_pos : 0 < C2 := by
    have hnn : 0 ≤ ((k : ℝ) + 1) * |10 * C1 - C2| := by positivity
    linarith
  rw [Real.dist_eq]
  have habs : |C1 / C2 - 1 / 10| = |10 * C1 - C2| / (10 * C2) := by
    rw [show C1 / C2 - 1 / 10 = (10 * C1 - C2) / (10 * C2) by field_simp]
    rw [abs_div, abs_of_pos (by positivity : 0 < 10 * C2)]
  rw [habs]
  have hlt1 : |10 * C1 - C2| / (10 * C2) < 1 / ((k : ℝ) + 1) := by
    rw [div_lt_div_iff₀ (by positivity : 0 < 10 * C2) hk_r]
    nlinarith
  exact lt_trans hlt1 hk
