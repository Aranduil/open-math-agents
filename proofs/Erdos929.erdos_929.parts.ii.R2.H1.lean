import OMAReductions.R_Erdos929_erdos_929_parts_ii_R2
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos929_erdos_929_parts_ii_R2.H1 := by
  intro h ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm0 := Nat.cast_pos.1 ((by positivity : (0 : ℝ) < 1 / ε).trans hm)
  filter_upwards [h m hm0, eventually_ge_atTop 1] with k hk h1
  rw [div_lt_iff₀ hε] at hm
  refine le_of_pow_le_pow_left₀ hm0.ne' (by positivity) ?_
  calc _ = (k : ℝ) ^ ((1 - ε) * m) := by rw [Real.rpow_mul (Nat.cast_nonneg k), Real.rpow_natCast]
    _ ≤ (k : ℝ) ^ ((m - 1 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h1)
        (by rw [Nat.cast_sub hm0]; push_cast; nlinarith)
    _ ≤ _ := by
        rw [Real.rpow_natCast]
        exact_mod_cast hk
