import OMAReductions.R_Erdos382_erdos_382_parts_i_R2
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos382_erdos_382_parts_i_R2.H1 := by
  intro h ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm0 := Nat.cast_pos.1 ((by positivity : (0 : ℝ) < 1 / ε).trans hm)
  obtain ⟨N, hN⟩ := h m hm0
  filter_upwards [eventually_ge_atTop (N + 1)] with v hv u huv
  rw [div_lt_iff₀ hε] at hm
  refine le_of_pow_le_pow_left₀ hm0.ne' (by positivity) ?_
  calc _ ≤ (v : ℝ) ^ (1 : ℝ) := by
        rw [Real.rpow_one]
        exact_mod_cast hN v (by omega) u huv
    _ ≤ (v : ℝ) ^ (ε * m) := Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast (by omega : 1 ≤ v)) (by nlinarith)
    _ = _ := by rw [Real.rpow_mul (Nat.cast_nonneg v), Real.rpow_natCast]
