import OMAStatements.S_oeis_a062071
import Mathlib

open OMA.S_oeis_a062071 Filter Topology

theorem OMA.solution : type_of% @OMA.S_oeis_a062071.main := by
  have bd (n d : ℕ) (hn : 0 < n) (hd : 0 < d) : 1 / (d : ℝ) - 1 / (n : ℝ) ≤ ((n / d : ℕ) : ℝ) / n ∧ ((n / d : ℕ) : ℝ) / n ≤ 1 / (d : ℝ) := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have qr : ((n % d : ℕ) : ℝ) + (d : ℝ) * ((n / d : ℕ) : ℝ) = n := by exact_mod_cast Nat.mod_add_div n d
    have : ((n % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt n hd
    have : (0 : ℝ) ≤ ((n % d : ℕ) : ℝ) := by positivity
    exact ⟨by rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ hd' hn']; nlinarith,
      by rw [div_le_div_iff₀ hn' hd']; nlinarith⟩
  have hs : Summable fun k => 1 / (denominator k : ℝ) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => one_div_le_one_div_of_le (by positivity) ?_)
      (show Summable fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2 by
        simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff (f := fun k : ℕ => 1 / (k : ℝ) ^ 2) 1).mpr
          (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)))
    exact_mod_cast (show (k + 1) ^ 2 ≤ denominator k by cases k with | zero => decide | succ j => exact Nat.pow_le_pow_right (by omega) (by omega))
  have hd (k : ℕ) : 0 < denominator k := by unfold denominator; positivity
  have h := tendsto_tsum_of_dominated_convergence (f := fun n k => ((n / denominator k : ℕ) : ℝ) / n) hs
    (fun k => tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun n : ℕ => 1 / (denominator k : ℝ) - 1 / (n : ℝ)) atTop (𝓝 (1 / (denominator k : ℝ))) by
        simpa using (tendsto_const_nhds (x := 1 / (denominator k : ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat 1))
      tendsto_const_nhds
      (by filter_upwards [eventually_gt_atTop 0] with n hn using (bd n _ hn (hd k)).1)
      (by filter_upwards [eventually_gt_atTop 0] with n hn using (bd n _ hn (hd k)).2))
    (by filter_upwards [eventually_gt_atTop 0] with n hn; intro k
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact (bd n _ hn (hd k)).2)
  simp only [tsum_div_const] at h
  have pos : 0 < constantValue := hs.tsum_pos (fun _ => by positivity) 0 (by norm_num [denominator])
  change Tendsto (fun n : ℕ => floorSum n / (n : ℝ)) atTop (𝓝 constantValue) at h
  have h' := h.div_const constantValue
  rw [div_self pos.ne'] at h'; simpa only [div_div, mul_comm] using h'
