import OMAReductions.R_Erdos935_erdos_935_parts_i_R2
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos935_erdos_935_parts_i_R2.H1 := by
  intro h ε hε ℓ hℓ
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / ε)
  filter_upwards [h j (Nat.cast_pos.1 ((by positivity : (0 : ℝ) < 1 / ε).trans hj)) ℓ hℓ,
    eventually_ge_atTop 1] with n hn h1
  rw [div_lt_iff₀ hε] at hj
  refine lt_of_pow_lt_pow_left₀ j (by positivity) ?_
  calc _ < (n : ℝ) ^ ((2 * j + 1 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
        exact_mod_cast hn
    _ ≤ (n : ℝ) ^ ((2 + ε) * j) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h1)
        (by push_cast; nlinarith)
    _ = _ := by rw [Real.rpow_mul (Nat.cast_nonneg n), Real.rpow_natCast]
