import OMAReductions.R_FlintCooksonHills_cookson_hills_series_converges_R3_H2_R1

/-
Copyright 2026 OpenAI. Apache License 2.0.
https://www.apache.org/licenses/LICENSE-2.0
改编自 OpenAI, The irrationality exponent of pi is 2,
https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/PiExponent
沿用 lefttosolve2/open-math-agents (57b97dbb22c4aeb833ae10b6a23e64d212195990)
中本题 R2 的 Lean 移植。感谢 mucoucah、ptc-prover-bot、LordMike 及原归约贡献者。
本归约在指数 9/4 处连接分析和几何，统一使用带误差界的逼近数据。
-/

theorem dist_mul_pos {α : ℝ} (hα : Irrational α) {q : ℕ}
    (hq : 0 < q) : 0 < |(q : ℝ) * α - (round ((q : ℝ) * α) : ℝ)| := by
  exact abs_pos.mpr (sub_ne_zero.mpr ((hα.natCast_mul hq.ne').ne_int _))

theorem round_div_pi_nonneg (n : ℕ) : 0 ≤ round ((n : ℝ) / Real.pi) := by
  have h := sub_half_lt_round ((n : ℝ) / Real.pi)
  have hn : (0 : ℝ) ≤ (n : ℝ) / Real.pi := by positivity
  have hh : (-1 : ℝ) < (round ((n : ℝ) / Real.pi) : ℝ) := by linarith
  have : (-1 : ℤ) < round ((n : ℝ) / Real.pi) := by exact_mod_cast hh
  omega

theorem grp_cast (n : ℕ) :
    (((round ((n : ℝ) / Real.pi)).toNat : ℕ) : ℝ) = round ((n : ℝ) / Real.pi) := by
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (round_div_pi_nonneg n)]

theorem grp_distance (n : ℕ) :
    |(n : ℝ) - ((round ((n : ℝ) / Real.pi)).toNat : ℝ) * Real.pi| ≤ Real.pi / 2 := by
  have hh := mul_le_mul_of_nonneg_right (abs_sub_round ((n : ℝ) / Real.pi)) Real.pi_pos.le
  rw [grp_cast]
  calc
    |(n : ℝ) - (round ((n : ℝ) / Real.pi) : ℝ) * Real.pi| =
        |(n : ℝ) / Real.pi - (round ((n : ℝ) / Real.pi) : ℝ)| * Real.pi := by
      calc
        _ = |((n : ℝ) / Real.pi - (round ((n : ℝ) / Real.pi) : ℝ)) * Real.pi| := by
          congr 1
          field_simp
        _ = _ := by rw [abs_mul, abs_of_pos Real.pi_pos]
    _ ≤ Real.pi / 2 := by linarith

theorem grp_pos {n : ℕ} (hn : 2 ≤ n) : 0 < (round ((n : ℝ) / Real.pi)).toNat := by
  have hh := grp_distance n
  have hlow := (abs_le.mp hh).2
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  by_contra h
  have hz : (round ((n : ℝ) / Real.pi)).toNat = 0 := Nat.eq_zero_of_not_pos h
  rw [hz] at hlow
  norm_num at hlow
  linarith [Real.pi_lt_four]

theorem grp_lower {n : ℕ} (hn : 2 ≤ n) :
    Real.pi * ((round ((n : ℝ) / Real.pi)).toNat : ℝ) / 2 ≤ n := by
  have hh := (abs_le.mp (grp_distance n)).1
  have hq : (1 : ℝ) ≤ ((round ((n : ℝ) / Real.pi)).toNat : ℝ) := by
    exact_mod_cast grp_pos hn
  nlinarith [Real.pi_pos]

theorem abs_sin_lower_dist (n : ℕ) :
    (2 / Real.pi) * |((round ((n : ℝ) / Real.pi)).toNat : ℝ) * Real.pi -
      (round (((round ((n : ℝ) / Real.pi)).toNat : ℝ) * Real.pi) : ℝ)| ≤
      |Real.sin n| := by
  have hs := Real.mul_abs_le_abs_sin (grp_distance n)
  have hd := round_le (((round ((n : ℝ) / Real.pi)).toNat : ℝ) * Real.pi) (n : ℤ)
  have heq : |Real.sin ((n : ℝ) - ((round ((n : ℝ) / Real.pi)).toNat : ℝ) * Real.pi)| =
      |Real.sin n| := by
    rw [Real.sin_sub_nat_mul_pi, abs_mul, abs_pow]
    norm_num
  rw [heq] at hs
  have : |((round ((n : ℝ) / Real.pi)).toNat : ℝ) * Real.pi -
      (round (((round ((n : ℝ) / Real.pi)).toNat : ℝ) * Real.pi) : ℝ)| ≤
      |(n : ℝ) - ((round ((n : ℝ) / Real.pi)).toNat : ℝ) * Real.pi| := by
    simpa only [Int.cast_natCast, abs_sub_comm] using hd
  exact (mul_le_mul_of_nonneg_left this (by positivity)).trans hs

theorem grp_residue_injective : Function.Injective
    (fun n : ℕ => ((round ((n : ℝ) / Real.pi)).toNat,
      (⟨n % 4, Nat.mod_lt n (by norm_num)⟩ : Fin 4))) := by
  intro a b hab
  have hg : (round ((a : ℝ) / Real.pi)).toNat = (round ((b : ℝ) / Real.pi)).toNat :=
    congrArg Prod.fst hab
  have hm : a % 4 = b % 4 := congrArg (fun x : ℕ × Fin 4 => (x.2 : ℕ)) hab
  have ha := abs_le.mp (grp_distance a)
  have hb := abs_le.mp (grp_distance b)
  rw [hg] at ha
  have habR : (a : ℝ) - b < 4 := by linarith [Real.pi_lt_four]
  have hbaR : (b : ℝ) - a < 4 := by linarith [Real.pi_lt_four]
  have habN : a < b + 4 := by exact_mod_cast (show (a : ℝ) < b + 4 by linarith)
  have hbaN : b < a + 4 := by exact_mod_cast (show (b : ℝ) < a + 4 by linarith)
  omega

theorem flint_term_le_dist_term {n : ℕ} (hn : 2 ≤ n) :
    1 / ((n : ℝ) ^ 3 * Real.sin n ^ 2) ≤
      4 / (((round ((n : ℝ) / Real.pi)).toNat : ℝ) ^ 3 *
        |((round ((n : ℝ) / Real.pi)).toNat : ℝ) * Real.pi -
          (round (((round ((n : ℝ) / Real.pi)).toNat : ℝ) * Real.pi) : ℝ)| ^ 2) := by
  set m : ℕ := (round ((n : ℝ) / Real.pi)).toNat with hmdef
  set D : ℝ := |(m : ℝ) * Real.pi - (round ((m : ℝ) * Real.pi) : ℝ)| with hDdef
  have hqN : 0 < m := grp_pos hn
  have hq : (0 : ℝ) < m := by exact_mod_cast hqN
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd : 0 < D := dist_mul_pos irrational_pi hqN
  have hlow : (2 / Real.pi) * D ≤ |Real.sin n| := abs_sin_lower_dist n
  have h2 : D ≤ 2 * |Real.sin n| := by
    have hp : 0 < Real.pi := Real.pi_pos
    have hm := (div_le_iff₀ hp).mp (show 2 * D / Real.pi ≤ |Real.sin n| by
      simpa only [div_mul_eq_mul_div] using hlow)
    nlinarith [Real.pi_lt_four]
  have hs : 0 < Real.sin n ^ 2 := by
    have : Real.sin n ≠ 0 := by
      intro hzero
      rw [hzero, abs_zero, mul_zero] at h2
      linarith
    exact sq_pos_of_ne_zero this
  have hqle : (m : ℝ) ≤ n := by
    have h := grp_lower hn
    nlinarith [Real.pi_gt_three]
  have hcube := pow_le_pow_left₀ hq.le hqle 3
  have hd2 : D ^ 2 ≤ 4 * Real.sin n ^ 2 := by
    nlinarith [sq_abs (Real.sin n), sq_nonneg (2 * |Real.sin n| - D)]
  have hp : (m : ℝ) ^ 3 * D ^ 2 ≤ 4 * ((n : ℝ) ^ 3 * Real.sin n ^ 2) := by
    calc
      _ ≤ (m : ℝ) ^ 3 * (4 * Real.sin n ^ 2) :=
        mul_le_mul_of_nonneg_left hd2 (by positivity)
      _ ≤ (n : ℝ) ^ 3 * (4 * Real.sin n ^ 2) :=
        mul_le_mul_of_nonneg_right hcube (by positivity)
      _ = _ := by ring
  exact (div_le_div_iff₀ (mul_pos (pow_pos hnR 3) hs)
    (mul_pos (pow_pos hq 3) (sq_pos_of_pos hd))).mpr (by simpa using hp)

theorem summable_grp_comp {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n)
    (hf : Summable f) :
    Summable (fun n : ℕ => f (round ((n : ℝ) / Real.pi)).toNat) := by
  have hp : Summable (fun p : ℕ × Fin 4 => f p.1) := by
    apply (summable_prod_of_nonneg (fun p => hf0 p.1)).mpr
    constructor
    · intro n
      exact Summable.of_finite
    · simpa using hf.mul_left 4
  exact hp.comp_injective grp_residue_injective

theorem flint_of_dist_summable
    (h : Summable (fun q : ℕ =>
      1 / ((q : ℝ) ^ 3 * |(q : ℝ) * Real.pi - (round ((q : ℝ) * Real.pi) : ℝ)| ^ 2))) :
    Summable (fun n : ℕ => 1 / ((n : ℝ) ^ 3 * Real.sin n ^ 2)) := by
  have hh : Summable (fun q : ℕ =>
      4 / ((q : ℝ) ^ 3 * |(q : ℝ) * Real.pi - (round ((q : ℝ) * Real.pi) : ℝ)| ^ 2)) := by
    simpa only [mul_one_div] using h.mul_left 4
  have hcomp := summable_grp_comp (fun q => by positivity) hh
  have htail := (summable_nat_add_iff 2).mpr hcomp
  apply (summable_nat_add_iff 2).mp
  exact Summable.of_nonneg_of_le (fun n => by positivity)
    (fun n => flint_term_le_dist_term (show 2 ≤ n + 2 by omega)) htail

theorem OMA.solution : OMA.R_FlintCooksonHills_cookson_hills_series_converges_R3_H2_R1.H1 := by
  exact flint_of_dist_summable
