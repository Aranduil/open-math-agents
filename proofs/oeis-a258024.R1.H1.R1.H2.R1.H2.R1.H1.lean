import OMAReductions.R_oeis_a258024_R1_H1_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex
-- Source: reductions/oeis-a258024.R1.lean (tangent angle reduction)

/-!
For an integer x between 0 and 1200, put d = 2⌊x/π⌋ + 1 and z = πd/2 - x.
The odd integer 355d - 226x keeps |z| above 1/250. Hence every orbit
starting in this range stays in [-1200,1200]. On the positive side of z,
the integer 11d - 7x gives a sharper bound that rules out fixed points
of either sign with absolute value at least two.
-/

namespace OMA.A258024Fixed

open OMA.S_oeis_a258024

private lemma pole_gap (x k : ℤ) (z : ℝ) (hx : x ≤ 1200) (hk : 0 ≤ k)
    (he : z = Real.pi * (2 * (k : ℝ) + 1) / 2 - x) (hr : z < Real.pi / 2) :
    1 / 250 < |z| := by
  have hd : 0 < 2 * (k : ℝ) + 1 := by exact_mod_cast (show 0 < 2 * k + 1 by omega)
  have hl := mul_lt_mul_of_pos_right Real.pi_gt_d6 hd
  have hu := mul_lt_mul_of_pos_right Real.pi_lt_d6 hd
  have hx' : (x : ℝ) ≤ 1200 := by exact_mod_cast hx
  have hb : 2 * (k : ℝ) + 1 < 801 := by
    linarith only [he, hr, hx', hl, Real.pi_lt_four]
  rcases (show 1 ≤ 355 * (2 * k + 1) - 226 * x ∨
      355 * (2 * k + 1) - 226 * x ≤ -1 by omega) with h | h
  · have h' : 1 ≤ 355 * (2 * (k : ℝ) + 1) - 226 * (x : ℝ) := by exact_mod_cast h
    linarith only [he, hl, hb, h', le_abs_self z]
  · have h' : 355 * (2 * (k : ℝ) + 1) - 226 * (x : ℝ) ≤ -1 := by exact_mod_cast h
    linarith only [he, hu, hb, h', neg_le_abs z]

private lemma left_gap (x k : ℤ) (z : ℝ) (hx : 2 ≤ x) (hu : x ≤ 250) (hk : 0 ≤ k)
    (he : z = Real.pi * (2 * (k : ℝ) + 1) / 2 - x) (hz : 0 < z) :
    1 < ((x : ℝ) - 1) * z := by
  have hd : 0 < 2 * (k : ℝ) + 1 := by exact_mod_cast (show 0 < 2 * k + 1 by omega)
  have hm0 : 0 < 11 * (2 * (k : ℝ) + 1) - 7 * (x : ℝ) := by
    linarith only [he, hz, hd, mul_lt_mul_of_pos_right Real.pi_lt_d6 hd]
  have hm : 1 ≤ 11 * (2 * k + 1) - 7 * x := by
    have : 0 < 11 * (2 * k + 1) - 7 * x := by exact_mod_cast hm0
    omega
  have bound (m : ℤ) (h : m ≤ 11 * (2 * k + 1) - 7 * x) :
      300 * (m : ℝ) - x < 2300 * z := by
    have h' : (m : ℝ) ≤ 11 * (2 * (k : ℝ) + 1) - 7 * (x : ℝ) := by exact_mod_cast h
    linarith only [he, h', hm0, hd, mul_lt_mul_of_pos_right Real.pi_gt_d6 hd]
  by_cases h2 : x = 2
  · have h := bound 8 (by omega)
    subst x
    norm_num at h ⊢
    linarith only [h]
  by_cases hs : x ≤ 8
  · have h3 : 3 ≤ x := by omega
    have h := bound 5 (by
      rcases (show k ≤ 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with h | h | h | h <;> omega)
    have hx' : (3 : ℝ) ≤ x := by exact_mod_cast h3
    have hu' : (x : ℝ) ≤ 8 := by exact_mod_cast hs
    norm_num at h
    have hmul := mul_le_mul_of_nonneg_right
      (show (2 : ℝ) ≤ (x : ℝ) - 1 by linarith only [hx']) hz.le
    linarith only [h, hu', hmul]
  · have h := bound 1 hm
    norm_num at h
    have hx' : (9 : ℝ) ≤ x := by exact_mod_cast (show 9 ≤ x by omega)
    have hu' : (x : ℝ) ≤ 250 := by exact_mod_cast hu
    have hm' := mul_lt_mul_of_pos_left h (show 0 < (x : ℝ) - 1 by linarith only [hx'])
    have hq := mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hu')
    linarith only [hx', hm', hq]

private lemma tan_bounds (x : ℤ) (hx0 : 0 ≤ x) (hx : x ≤ 1200) :
    |Real.tan (x : ℝ)| < 250 ∧ (2 ≤ x → Real.tan (x : ℝ) < (x : ℝ) - 1) := by
  let k : ℤ := ⌊(x : ℝ) / Real.pi⌋
  let z : ℝ := Real.pi * (2 * (k : ℝ) + 1) / 2 - x
  have hk : 0 ≤ k := by
    apply Int.le_floor.mpr
    have hx0' : (0 : ℝ) ≤ x := by exact_mod_cast hx0
    simpa using div_nonneg hx0' Real.pi_pos.le
  have hkl : (k : ℝ) ≤ (x : ℝ) / Real.pi := Int.floor_le _
  have hkr : (x : ℝ) / Real.pi < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hl := (le_div_iff₀ Real.pi_pos).mp hkl
  have hr := (div_lt_iff₀ Real.pi_pos).mp hkr
  by_cases he : (x : ℝ) = k * Real.pi
  · have hzero : Real.tan (x : ℝ) = 0 := by rw [he, Real.tan_int_mul_pi]
    rw [hzero, abs_zero]
    refine ⟨by norm_num, fun hx2 => ?_⟩
    have h : (2 : ℝ) ≤ x := by exact_mod_cast hx2
    linarith only [h]
  have hzl : -(Real.pi / 2) < z := by dsimp [z]; linarith only [hr]
  have hzr : z < Real.pi / 2 := by
    dsimp [z]
    linarith only [lt_of_le_of_ne hl (Ne.symm he)]
  have ht : Real.tan (x : ℝ) = (Real.tan z)⁻¹ := by
    have ha : (x : ℝ) - k * Real.pi = Real.pi / 2 - z := by dsimp [z]; ring
    rw [← Real.tan_sub_int_mul_pi (x : ℝ) k, ha, Real.tan_pi_div_two_sub]
  have gap := pole_gap x k z hx hk rfl hzr
  have hb : |Real.tan (x : ℝ)| < 250 := by
    have habs : |Real.tan z| = Real.tan |z| := by
      rcases le_or_gt 0 z with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.tan_nonneg_of_nonneg_of_le_pi_div_two h hzr.le)]
      · rw [abs_of_neg h, Real.tan_neg, abs_of_neg (Real.tan_neg_of_neg_of_pi_div_two_lt h hzl)]
    have h := gap.trans_le (Real.le_tan (abs_nonneg z) (abs_lt.mpr ⟨hzl, hzr⟩))
    rw [ht, abs_inv, habs, ← one_div]
    apply (div_lt_iff₀ (show 0 < Real.tan |z| by linarith only [h])).mpr
    linarith only [h]
  refine ⟨hb, fun hx2 => ?_⟩
  by_cases hu : x ≤ 250
  · have hx2' : (2 : ℝ) ≤ x := by exact_mod_cast hx2
    by_cases hp : 0 < z
    · have h := Real.le_tan hp.le hzr
      rw [ht, ← one_div]
      apply (div_lt_iff₀ (hp.trans_le h)).mpr
      exact (left_gap x k z hx2 hu hk rfl hp).trans_le
        (mul_le_mul_of_nonneg_left h (by linarith only [hx2']))
    · have hn : z < 0 := by
        rw [abs_of_nonpos (le_of_not_gt hp)] at gap
        linarith only [gap]
      rw [ht, ← one_div]
      exact (div_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 1)
        (Real.tan_neg_of_neg_of_pi_div_two_lt hn hzl)).trans (by linarith only [hx2'])
  · have h : (251 : ℝ) ≤ x := by exact_mod_cast (show 251 ≤ x by omega)
    linarith only [h, (abs_lt.mp hb).2]

private lemma closed (x : ℤ) (hx : |x| ≤ 1200) : |g x| ≤ 1200 := by
  have ht : |Real.tan (x : ℝ)| < 250 := by
    rcases le_or_gt 0 x with h | h
    · exact (tan_bounds x h (by simpa [abs_of_nonneg h] using hx)).1
    · have hn : -x ≤ 1200 := by simpa [abs_of_neg h] using hx
      simpa [Real.tan_neg] using (tan_bounds (-x) (by omega) hn).1
  have hl : (g x : ℝ) ≤ Real.tan (x : ℝ) := Int.floor_le _
  have hu : Real.tan (x : ℝ) < (g x : ℝ) + 1 := Int.lt_floor_add_one _
  have hl' : (-1200 : ℝ) ≤ (g x : ℝ) := by linarith only [hu, (abs_lt.mp ht).1]
  have hu' : (g x : ℝ) ≤ 1200 := by linarith only [hl, (abs_lt.mp ht).2]
  exact abs_le.mpr ⟨by exact_mod_cast hl', by exact_mod_cast hu'⟩

private lemma fixed (x : ℤ) (hx : |x| ≤ 1200) (h : g x = x) : x = 0 ∨ x = 1 := by
  have hl : (g x : ℝ) ≤ Real.tan (x : ℝ) := Int.floor_le _
  have hu : Real.tan (x : ℝ) < (g x : ℝ) + 1 := Int.lt_floor_add_one _
  rw [h] at hl hu
  obtain ⟨hlo, hhi⟩ := abs_le.mp hx
  by_cases hp : 2 ≤ x
  · have ht := (tan_bounds x (by omega) hhi).2 hp
    exfalso
    linarith only [hl, ht]
  by_cases hn : x ≤ -2
  · have ht := (tan_bounds (-x) (by omega) (by omega)).2 (by omega)
    rw [Int.cast_neg, Real.tan_neg] at ht
    exfalso
    linarith only [hu, ht]
  by_cases hm : x = -1
  · have ht := Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two
      (show 0 ≤ Real.pi / 4 by positivity)
      (show (1 : ℝ) < Real.pi / 2 by linarith [Real.pi_gt_three])
      (show Real.pi / 4 < (1 : ℝ) by linarith [Real.pi_lt_four])
    rw [Real.tan_pi_div_four] at ht
    rw [hm, Int.cast_neg, Int.cast_one, Real.tan_neg] at hl
    exfalso
    linarith only [hl, ht]
  omega

end OMA.A258024Fixed

open OMA.A258024Fixed OMA.S_oeis_a258024 in
theorem OMA.solution : OMA.R_oeis_a258024_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n i _ hn hf
  have hi (j : ℕ) : |g^[j] (n : ℤ)| ≤ 1200 := by
    induction j with
    | zero =>
      change |(n : ℤ)| ≤ 1200
      rw [abs_of_nonneg (Int.natCast_nonneg n)]
      exact_mod_cast hn
    | succ j hj =>
      rw [Function.iterate_succ_apply']
      exact closed _ hj
  exact fixed _ (hi i) hf
