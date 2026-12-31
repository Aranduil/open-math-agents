import OMAReductions.R_oeis_a155764_R1
-- Credit: @Aranduil
-- Source: https://oeis.org/A155764 (Ya-Ping Lu's second conjecture)
-- Distance and record data: https://oeis.org/A047160 and https://oeis.org/A155765

namespace ShortGoldbach

/-- On each block we need only a coarse upper bound on the distance.
The blocks cover record positions five through ten. -/
def radius (m : ℕ) : ℕ :=
  if m < 28 then 6 else if m < 46 then 9 else if m < 121 then 15
  else if m < 146 then 27 else 39

lemma pairs : ∀ i : Fin 256, 22 < i.val →
    ∃ d : Fin 40, d.val ≤ radius i.val ∧
      (i.val - d.val).Prime ∧ (i.val + d.val).Prime := by
  decide +kernel

/-- Clear the fractional exponent by an exact fifth-power comparison. -/
lemma by_fifths {d m t : ℝ} (ht : 0 ≤ t) (h : t ≤ Real.log m)
    (hc : d ^ 5 < (1/8 : ℝ) ^ 5 * t ^ 18) :
    d < (1/8 : ℝ) * (Real.log m) ^ (3.6 : ℝ) := by
  have hn := ht.trans h
  apply lt_of_pow_lt_pow_left₀ 5 (by positivity)
  rw [mul_pow, ← Real.rpow_mul_natCast hn,
    show (3.6 : ℝ) * (5 : ℕ) = (18 : ℕ) by norm_num, Real.rpow_natCast]
  exact hc.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht h 18) (by positivity))

/-- The lower endpoints used for the logarithms are 81/4, 27,
729/16, 108 and 144, all products or quotients of powers of two and three. -/
lemma lower (m : ℕ) (hm : 22 < m) :
    (radius m : ℝ) < (1/8 : ℝ) * (Real.log (m : ℝ)) ^ (3.6 : ℝ) := by
  have hm' : (22 : ℝ) < m := by exact_mod_cast hm
  unfold radius
  split_ifs with a b c e
  · apply by_fifths (t := 3) (by norm_num) _ (by norm_num)
    refine le_trans ?_ (Real.log_le_log (x := 3^4 / 2^2) (by norm_num) (by linarith))
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9, Real.log_three_gt_d9]
  · have hb : (28 : ℝ) ≤ m := by exact_mod_cast le_of_not_gt a
    apply by_fifths (t := 3.29) (by norm_num) _ (by norm_num)
    refine le_trans ?_ (Real.log_le_log (x := 3^3) (by norm_num) (by linarith))
    rw [Real.log_pow]
    norm_num
    linarith [Real.log_three_gt_d9]
  · have hc : (46 : ℝ) ≤ m := by exact_mod_cast le_of_not_gt b
    apply by_fifths (t := 3.81) (by norm_num) _ (by norm_num)
    refine le_trans ?_ (Real.log_le_log (x := 3^6 / 2^4) (by norm_num) (by linarith))
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9, Real.log_three_gt_d9]
  · have hd : (121 : ℝ) ≤ m := by exact_mod_cast le_of_not_gt c
    apply by_fifths (t := 4.68) (by norm_num) _ (by norm_num)
    refine le_trans ?_ (Real.log_le_log (x := 3^3 * 2^2) (by norm_num) (by linarith))
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    norm_num
    linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]
  · have he : (146 : ℝ) ≤ m := by exact_mod_cast le_of_not_gt e
    apply by_fifths (t := 4.96) (by norm_num) _ (by norm_num)
    refine le_trans ?_ (Real.log_le_log (x := 3^2 * 2^4) (by norm_num) (by linarith))
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    norm_num
    linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]

/-- A smaller coefficient on an extended initial interval. -/
theorem one_eighth (m : ℕ) (hm : 22 < m) (hu : m < 256) :
    ∃ d : ℕ, (m - d).Prime ∧ (m + d).Prime ∧
      (d : ℝ) < (1/8 : ℝ) * (Real.log (m : ℝ)) ^ (3.6 : ℝ) := by
  obtain ⟨d, hd, hp, hq⟩ := pairs ⟨m, hu⟩ hm
  exact ⟨d.val, hp, hq, lt_of_le_of_lt (by exact_mod_cast hd) (lower m hm)⟩

end ShortGoldbach

theorem OMA.solution : OMA.R_oeis_a155764_R1.H2 := by
  intro m hm hu
  obtain ⟨d, hp, hq, hd⟩ := ShortGoldbach.one_eighth m hm (by omega)
  have hn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
  exact ⟨d, hp, hq, hd.trans_le (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))⟩

