import OMAReductions.R_oeis_a083214_R1
import Mathlib

open Filter Asymptotics

open OMA.S_oeis_a083214 in
theorem OMA.solution : OMA.R_oeis_a083214_R1.H1 := by
  intro h
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / c)
  have hm0 := (by positivity : (0 : ℝ) < 1 / c).trans hm
  obtain ⟨N, hN⟩ := h m (Nat.cast_pos.1 hm0)
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  obtain ⟨h1, h2⟩ := hN n hn
  rw [div_lt_iff₀ hc] at hm
  have h1' : (m : ℝ) * a n ≤ (3 * m + 1) * n := by exact_mod_cast h1
  have h2' : 3 * (m : ℝ) * n ≤ m * a n + n := by exact_mod_cast h2
  have := mul_nonneg (sub_nonneg.2 hm.le) (Nat.cast_nonneg (α := ℝ) n)
  rw [Real.norm_eq_abs, Real.norm_natCast, abs_le]
  constructor <;> refine le_of_mul_le_mul_left ?_ hm0 <;> nlinarith
