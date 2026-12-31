import OMAReductions.R_Erdos824_erdos_824_variants_squarefree_R2
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos824_erdos_824_variants_squarefree_R2.H1 := by
  intro h ε hε
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / ε)
  filter_upwards [h j (Nat.cast_pos.1 ((by positivity : (0 : ℝ) < 1 / ε).trans hj)),
    eventually_ge_atTop 1] with x hx h1
  rw [div_lt_iff₀ hε] at hj
  have hx0 : (0 : ℝ) < x := by exact_mod_cast h1
  refine lt_of_pow_lt_pow_left₀ j (by positivity) ?_
  calc ((x : ℝ) ^ (2 - ε)) ^ j ≤ (x : ℝ) ^ (2 * j - 1 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h1) (by nlinarith)
    _ < (Erdos824.hSquarefree x : ℝ) ^ j := by
        rw [Real.rpow_sub hx0, Real.rpow_one, div_lt_iff₀ hx0,
          show (2 * (j : ℝ)) = ((2 * j : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
        exact_mod_cast hx
