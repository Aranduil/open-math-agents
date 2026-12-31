import OMAReductions.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R2
import Mathlib

open Filter EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R2.H1 := by
  intro h
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / c)
  obtain ⟨N, hN⟩ := h m
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  rw [div_lt_iff₀ hc] at hm
  have h1 : (m : ℝ) * Erdos661.minimalCrossDistances ℝ² n ≤ minimalDistinctDistances ℝ² (2 * n) := by exact_mod_cast hN n hn
  rw [Real.norm_natCast, Real.norm_natCast]
  linarith [mul_nonneg (sub_nonneg.2 hm.le) (Nat.cast_nonneg (α := ℝ) (Erdos661.minimalCrossDistances ℝ² n)),
    mul_le_mul_of_nonneg_left h1 hc.le]
