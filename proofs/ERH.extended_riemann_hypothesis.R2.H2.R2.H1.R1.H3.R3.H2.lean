import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H3_R3

/-!
# Mellin evaluation of the smoothed Mobius sum in absolute convergence

Proves `OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H3_R3.H2`:
for `1 < s.re`, `χ.LFunction s * (s * (s + 1) * mellin B (-s - 1)) = 1`.

Credit: @mauricerobert2004-sys
-/

section

open DirichletCharacter Finset MeasureTheory Set Complex
open scoped ArithmeticFunction.Moebius

private lemma term_integral {s : ℂ} (hs : 1 < s.re) {n : ℕ} (hn : n ≠ 0) :
    ∫ x : ℝ in Ioi 0, (x : ℂ) ^ (-s - 2) * (max 0 (x - n) : ℝ) = n ^ (-s) / (s * (s + 1)) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hs0 := ne_zero_of_one_lt_re hs
  have hs1 : s + 1 ≠ 0 := ne_zero_of_re_pos (by simp; linarith)
  have hre1 : (-s - 1).re < -1 := by simp; linarith
  have hre2 : (-s - 2).re < -1 := by simp; linarith
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (Ioi_subset_Ioi hn0.le)
      fun x hx => by simp [max_eq_left (sub_nonpos.2 (notMem_Ioi.1 hx.2))],
    setIntegral_congr_fun measurableSet_Ioi
      (g := fun x : ℝ => (x : ℂ) ^ (-s - 1) - n * (x : ℂ) ^ (-s - 2)) fun x (hx : (n : ℝ) < x) => ?_,
    integral_sub (integrableOn_Ioi_cpow_of_lt hre1 hn0)
      ((integrableOn_Ioi_cpow_of_lt hre2 hn0).const_mul _), integral_const_mul,
    integral_Ioi_cpow_of_lt hre1 hn0, integral_Ioi_cpow_of_lt hre2 hn0, ofReal_natCast,
    show -s - 2 + 1 = -s - 1 by ring, show -s - 1 + 1 = -s by ring,
    cpow_sub _ _ (show (n : ℂ) ≠ 0 by exact_mod_cast hn), cpow_one, show -s - 1 = -(s + 1) by ring]
  · field_simp
    ring
  · dsimp only
    rw [max_eq_right (sub_nonneg.2 hx.le), show -s - 1 = -s - 2 + 1 by ring,
      cpow_add _ _ (ofReal_ne_zero.2 (hn0.trans hx).ne'), cpow_one]
    push_cast
    ring

theorem OMA.solution : OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H3_R3.H2 := by
  intro q _ _ χ _ M B s hs
  have hs0 := ne_zero_of_one_lt_re hs
  have hs1 : s + 1 ≠ 0 := ne_zero_of_re_pos (by simp; linarith)
  let F (n : ℕ) (x : ℝ) := χ n * μ n * ((x : ℂ) ^ (-s - 2) * (max 0 (x - n) : ℝ))
  have hint : ∀ n, IntegrableOn (F n) (Ioi 0) := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F]
    · exact (Integrable.of_integral_ne_zero
        (by rw [term_integral hs hn]; simp [hn, hs0, hs1])).const_mul _
  have hsum : Summable fun n => ∫ x in Ioi 0, ‖F n x‖ := by
    refine .of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
      ((summable_one_div_nat_cpow (p := s.re).2 (by simpa)).div_const (s.re * (s.re + 1))).norm
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F]; positivity
    · rw [one_div, ← cpow_neg, ← term_integral (s := s.re) (by simpa) hn,
        ← setIntegral_congr_fun measurableSet_Ioi
          (f := fun x : ℝ => ((‖(x : ℂ) ^ (-s - 2) * (max 0 (x - n) : ℝ)‖ : ℝ) : ℂ))
          fun x (hx : 0 < x) => by simp [norm_cpow_eq_rpow_re_of_pos hx, ofReal_cpow hx.le],
        integral_complex_ofReal, norm_real]
      simp only [F, norm_mul (χ n * μ n), integral_const_mul]
      refine (mul_le_of_le_one_left (integral_nonneg fun _ => norm_nonneg _) ?_).trans
        (Real.le_norm_self _)
      rw [norm_mul]
      exact mul_le_one₀ (χ.norm_le_one _) (norm_nonneg _)
        (by rw [norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one)
  have h : mellin B (-s - 1) = LSeries (fun n => χ n * μ n) s / (s * (s + 1)) := by
    rw [mellin, setIntegral_congr_fun measurableSet_Ioi (g := fun x => ∑' n, F n x) fun x _ => ?_,
      ← integral_tsum_of_summable_integral_norm hint hsum, LSeries, ← tsum_div_const]
    · refine tsum_congr fun n => ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [F]
      · rw [integral_const_mul, term_integral hs hn, LSeries.term_of_ne_zero hn, cpow_neg]
        ring
    · simp only [B, M, smul_eq_mul, ofReal_sum, mul_sum]
      rw [tsum_eq_sum (s := Icc 1 ⌊x⌋₊) fun n hn => ?_, sum_comm]
      · refine sum_congr rfl fun n _ => ?_
        by_cases hu : IsUnit (n : ZMod q)
        · obtain ⟨u, hu⟩ := hu
          simp [F, ← hu, Units.val_inj, apply_ite ofReal, show -s - 1 - 1 = -s - 2 by ring]
          ring
        · simp [F, χ.map_nonunit hu,
            show ∀ a : (ZMod q)ˣ, (n : ZMod q) ≠ a from fun a h => hu ⟨a, h.symm⟩]
      · rcases eq_or_ne n 0 with rfl | h
        · simp [F]
        · have : x < n := Nat.lt_of_floor_lt (by simp at hn; omega)
          simp [F, max_eq_left (sub_nonpos.2 this.le)]
  rw [χ.LFunction_eq_LSeries hs, h, mul_div_cancel₀ _ (mul_ne_zero hs0 hs1)]
  exact LSeries.mul_mu_eq_one χ hs

end
