import OMAStatements.S_mo_452674_c2

open Filter Topology

open OMA.S_mo_452674_c2

namespace W452674

noncomputable def P (m : ℕ) : ℝ := ∏ i ∈ Finset.Ioc 0 m, wallisFactor i

theorem P_zero : P 0 = 1 := by simp [P]

theorem P_succ (m : ℕ) : P (m + 1) = P m * wallisFactor (m + 1) :=
  Finset.prod_Ioc_succ_top (Nat.zero_le m) wallisFactor

theorem factor_pos {i : ℕ} (hi : 0 < i) : 0 < wallisFactor i := by
  unfold wallisFactor
  split <;> positivity

theorem P_odd_step (j : ℕ) : P (2 * j + 1) =
    P (2 * j) * ((2 * (j : ℝ) + 2) / (2 * j + 1)) := by
  rw [P_succ, wallisFactor, if_pos (by omega)]
  push_cast
  ring

theorem P_even_step (j : ℕ) : P (2 * (j + 1)) =
    P (2 * j + 1) * ((2 * (j : ℝ) + 2) / (2 * j + 3)) := by
  rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, P_succ, wallisFactor, if_neg (by omega)]
  push_cast
  ring

theorem P_even (j : ℕ) : P (2 * j) = Real.Wallis.W j := by
  induction j with
  | zero => simp [P_zero, Real.Wallis.W]
  | succ j ih =>
    rw [P_even_step, P_odd_step, ih, Real.Wallis.W_succ, mul_assoc]

theorem P_bounds (m : ℕ) : 1 ≤ P m ∧ P m ≤ 2 := by
  have lower (j : ℕ) : 1 ≤ P (2 * j) := by
    induction j with
    | zero => simp [P_zero]
    | succ j ih =>
      rw [P_even_step, P_odd_step, mul_assoc]
      apply one_le_mul_of_one_le_of_one_le ih
      rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
      nlinarith
  have upper (j : ℕ) : P (2 * j + 1) ≤ 2 := by
    induction j with
    | zero => norm_num [P_succ, P_zero, wallisFactor]
    | succ j ih =>
      rw [P_odd_step, P_even_step, mul_assoc]
      have h : (2 * (j : ℝ) + 2) / (2 * j + 3) *
          ((2 * ((j + 1 : ℕ) : ℝ) + 2) / (2 * ((j + 1 : ℕ) : ℝ) + 1)) ≤ 1 := by
        push_cast
        rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
        nlinarith
      exact (mul_le_mul ih h (by positivity) (by norm_num)).trans (by norm_num)
  have oddLower (j : ℕ) : 1 ≤ P (2 * j + 1) := by
    rw [P_odd_step]
    exact one_le_mul_of_one_le_of_one_le (lower j) ((one_le_div (by positivity)).mpr (by linarith))
  rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [← two_mul]
    refine ⟨lower j, ?_⟩
    cases j with
    | zero => norm_num [P_zero]
    | succ j =>
      rw [P_even_step]
      exact (mul_le_mul (upper j) ((div_le_one (by positivity)).mpr (by linarith))
        (by positivity) (by norm_num)).trans (by norm_num)
  · exact ⟨oddLower j, upper j⟩

theorem P_even_le (j : ℕ) : P (2 * j) ≤ Real.pi / 2 := by
  rw [P_even]
  exact Real.Wallis.W_le j

theorem P_pos (m : ℕ) : 0 < P m := zero_lt_one.trans_le (P_bounds m).1

theorem block_pos (e : ℕ → ℕ) (k : ℕ) :
    0 < ∏ i ∈ Finset.Ioc (e k) (e (k + 1)), wallisFactor i := by
  apply Finset.prod_pos
  intro i hi
  exact factor_pos ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hi).1)

theorem log_grouped (e : ℕ → ℕ) (he : Monotone e) (h0 : e 0 = 0) (w : ℕ → ℝ) (N : ℕ) :
    Real.log (grouped e w N) =
      ∑ k ∈ Finset.range N, (w k - w (k + 1)) * Real.log (P (e (k + 1)))
        + w N * Real.log (P (e N)) := by
  induction N with
  | zero => simp [grouped, h0, P_zero]
  | succ n ih =>
    have hp : 0 < grouped e w n := by
      exact Finset.prod_pos fun k _ => Real.rpow_pos_of_pos (block_pos e k) _
    have hb : (∏ i ∈ Finset.Ioc (e n) (e (n + 1)), wallisFactor i) =
        P (e (n + 1)) / P (e n) := by
      rw [eq_div_iff (P_pos _).ne', mul_comm]
      exact Finset.prod_Ioc_consecutive wallisFactor (Nat.zero_le _) (he (Nat.le_succ n))
    have step : grouped e w (n + 1) = grouped e w n *
        (∏ i ∈ Finset.Ioc (e n) (e (n + 1)), wallisFactor i) ^ w n :=
      Finset.prod_range_succ _ _
    rw [step, Real.log_mul hp.ne'
      (Real.rpow_pos_of_pos (block_pos e n) _).ne', Real.log_rpow (block_pos e n),
      hb, Real.log_div (P_pos _).ne' (P_pos _).ne', Finset.sum_range_succ]
    rw [ih]
    ring

theorem log_P_bounds (m : ℕ) : 0 ≤ Real.log (P m) ∧ Real.log (P m) ≤ Real.log 2 :=
  ⟨Real.log_nonneg (P_bounds m).1, Real.log_le_log (P_pos m) (P_bounds m).2⟩

theorem summable_log (e : ℕ → ℕ) (c : ℝ) :
    Summable (fun k : ℕ => (2 / 3 * c) * (1 / 3 : ℝ) ^ k * Real.log (P (e (k + 1)))) := by
  have hg := summable_geometric_of_lt_one (r := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  apply ((hg.mul_left |2 / 3 * c|).mul_right (Real.log 2)).of_norm_bounded
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 3 : ℝ) ^ k),
    abs_of_nonneg (log_P_bounds _).1]
  exact mul_le_mul_of_nonneg_left (log_P_bounds _).2 (by positivity)

theorem grouped_tendsto (e : ℕ → ℕ) (he : Monotone e) (h0 : e 0 = 0) (c : ℝ) (w : ℕ → ℝ)
    (hw : ∀ k, w k = c * (1 / 3 : ℝ) ^ k) :
    Tendsto (grouped e w) atTop
      (𝓝 (Real.exp (∑' k : ℕ, (2 / 3 * c) * (1 / 3 : ℝ) ^ k * Real.log (P (e (k + 1)))))) := by
  have htail : Tendsto (fun n => w n * Real.log (P (e n))) atTop (𝓝 0) := by
    have hg := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 : ℝ) / 3) (by norm_num) (by norm_num)
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun n => |c| * (1 / 3 : ℝ) ^ n * Real.log 2)
      (by simpa using (hg.const_mul |c|).mul_const (Real.log 2)) (fun _ => norm_nonneg _) ?_
    intro n
    dsimp only
    rw [hw, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 3 : ℝ) ^ n),
      abs_of_nonneg (log_P_bounds _).1]
    exact mul_le_mul_of_nonneg_left (log_P_bounds _).2 (by positivity)
  have hs := ((summable_log e c).hasSum.tendsto_sum_nat.add htail).rexp
  rw [add_zero] at hs
  refine hs.congr fun n => ?_
  have hp : 0 < grouped e w n :=
    Finset.prod_pos fun k _ => Real.rpow_pos_of_pos (block_pos e k) _
  rw [← Real.exp_log hp, log_grouped e he h0]
  apply congrArg Real.exp
  apply congrArg (· + w n * Real.log (P (e n)))
  apply Finset.sum_congr rfl
  intro k _
  rw [hw, hw, pow_succ]
  ring

theorem tsum_log_le (e : ℕ → ℕ) (c : ℝ) (hc : 0 ≤ c) :
    ∑' k : ℕ, (2 / 3 * c) * (1 / 3 : ℝ) ^ k * Real.log (P (e (k + 1))) ≤ c * Real.log 2 := by
  have hg := summable_geometric_of_lt_one (r := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  calc
    _ ≤ ∑' k : ℕ, (2 / 3 * c) * (1 / 3 : ℝ) ^ k * Real.log 2 :=
      (summable_log e c).tsum_le_tsum
        (fun k => mul_le_mul_of_nonneg_left (log_P_bounds _).2 (by positivity))
        ((hg.mul_left _).mul_right _)
    _ = _ := by
      rw [tsum_mul_right, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring

theorem two_lt_sqrt_five : (2 : ℝ) < Real.sqrt 5 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

theorem part2 (e : ℕ → ℕ) (he : StrictMono e) (h0 : e 0 = 0) :
    ∃ L : ℝ, Tendsto (grouped e (fun k => (1 / 3 : ℝ) ^ (k + 1))) atTop (𝓝 L) ∧
      L ≤ (2 : ℝ) ^ ((1 : ℝ) / 3) ∧ L ≠ Real.sqrt 5 := by
  refine ⟨_, grouped_tendsto e he.monotone h0 (1 / 3) _ (fun k => by rw [pow_succ, mul_comm]), ?_⟩
  have h := Real.exp_le_exp.mpr (tsum_log_le e (1 / 3) (by norm_num))
  rw [mul_comm (1 / 3 : ℝ) (Real.log 2), ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  exact ⟨h, ((h.trans (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num))).trans_lt
    two_lt_sqrt_five).ne⟩

theorem part3 (e : ℕ → ℕ) (he : StrictMono e) (h0 : e 0 = 0) :
    ∃ L : ℝ, Tendsto (grouped e (fun k => (1 / 3 : ℝ) ^ k)) atTop (𝓝 L) ∧
      L ≤ 2 ∧ L ≠ Real.sqrt 5 := by
  refine ⟨_, grouped_tendsto e he.monotone h0 1 _ (fun k => (one_mul _).symm), ?_⟩
  have h := Real.exp_le_exp.mpr (tsum_log_le e 1 zero_le_one)
  rw [one_mul, Real.exp_log (by norm_num)] at h
  exact ⟨h, (h.trans_lt two_lt_sqrt_five).ne⟩

theorem P_two : P 2 = 4 / 3 := by
  rw [P_succ 1, P_succ 0, P_zero]
  norm_num [wallisFactor]

theorem P_eight : P 8 = 16384 / 11025 := by
  rw [P_succ 7, P_succ 6, P_succ 5, P_succ 4, P_succ 3, P_succ 2, P_two]
  norm_num [wallisFactor]

theorem doubled_sum_le :
    ∑' k : ℕ, (2 / 3 * (1 / 3 : ℝ)) * (1 / 3 : ℝ) ^ k * Real.log (P (3 ^ (k + 1) - 1)) ≤
      2 / 9 * Real.log (4 / 3) + 2 / 27 * Real.log (16384 / 11025)
        + 1 / 27 * Real.log (Real.pi / 2) := by
  let f := fun k : ℕ => (2 / 3 * (1 / 3 : ℝ)) * (1 / 3 : ℝ) ^ k *
    Real.log (P (3 ^ (k + 1) - 1))
  have hs : Summable f := summable_log (fun k => 3 ^ k - 1) (1 / 3)
  have hg := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (by norm_num : (1 : ℝ) / 3 < 1)
  have ht : (∑' k : ℕ, f (k + 2)) ≤
      ∑' k : ℕ, (2 / 81 : ℝ) * (1 / 3 : ℝ) ^ k * Real.log (Real.pi / 2) := by
    refine Summable.tsum_le_tsum ?_ ((summable_nat_add_iff 2).mpr hs) ((hg.mul_left _).mul_right _)
    intro k
    have he : ∃ j : ℕ, 3 ^ (k + 2 + 1) - 1 = 2 * j := by
      have ho : Odd (3 ^ (k + 2 + 1)) := (by decide : Odd (3 : ℕ)).pow
      obtain ⟨j, hj⟩ := ho
      exact ⟨j, by omega⟩
    obtain ⟨j, hj⟩ := he
    dsimp [f]
    rw [hj, pow_add]
    have hp : 0 < P (2 * j) := lt_of_lt_of_le zero_lt_one (P_bounds _).1
    calc
      _ = (2 / 81 : ℝ) * (1 / 3 : ℝ) ^ k * Real.log (P (2 * j)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_log hp (P_even_le j)) (by positivity)
  rw [tsum_mul_right, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at ht
  change (∑' k, f k) ≤ _
  rw [← hs.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one]
  apply le_trans (add_le_add_right ht _)
  norm_num [f, P_two, P_eight]

theorem doubled_numeric :
    2 * Real.exp (2 / 9 * Real.log (4 / 3) + 2 / 27 * Real.log (16384 / 11025)
        + 1 / 27 * Real.log (Real.pi / 2)) < 2.2326 := by
  let x := 2 / 9 * Real.log (4 / 3) + 2 / 27 * Real.log (16384 / 11025)
    + 1 / 27 * Real.log (Real.pi / 2)
  have h : (4 / 3 : ℝ) ^ 6 * (16384 / 11025 : ℝ) ^ 2 * (Real.pi / 2) <
      (1.1163 : ℝ) ^ 27 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right Real.pi_lt_d4.le (by norm_num : (0 : ℝ) ≤ 2)) (by norm_num))
    norm_num
  have hl := Real.log_lt_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hl
  push_cast at hl
  have hx : x < Real.log 1.1163 := by
    dsimp [x]
    linarith
  have he := Real.exp_lt_exp.mpr hx
  rw [Real.exp_log (by norm_num)] at he
  change 2 * Real.exp x < _
  linarith

theorem part4 :
    ∃ L : ℝ, Tendsto
        (fun N => 2 * grouped (fun k => 3 ^ k - 1) (fun k => (1 / 3 : ℝ) ^ (k + 1)) N)
        atTop (𝓝 L) ∧ L < 2.2326 ∧ L ≠ Real.sqrt 5 := by
  have hm : Monotone (fun k : ℕ => 3 ^ k - 1) := by
    intro i j hij
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) hij) _
  have ht := grouped_tendsto _ hm (by norm_num) (1 / 3) (fun k => (1 / 3 : ℝ) ^ (k + 1))
    (fun k => by rw [pow_succ, mul_comm])
  have hb := lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr doubled_sum_le) (by norm_num : (0 : ℝ) ≤ 2)) doubled_numeric
  have hs : (2.2326 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  exact ⟨_, ht.const_mul 2, hb, (hb.trans hs).ne⟩

/-! ## The first conjunct: the product and Sierpinski's constant -/

theorem product_limit : ∃ L : ℝ, Tendsto sierpinskiProduct atTop (𝓝 L) ∧ L < 1.851 := by
  let a := fun k : ℕ => ((2 * (k : ℝ) + 2) / (2 * k + 3)) * ((2 * k + 4) / (2 * k + 3))
  let b := fun k : ℕ => a k ^ ((1 : ℝ) / (k + 2))
  have ha (k : ℕ) : 0 < a k := by unfold a; positivity
  have hb (k : ℕ) : 0 < b k := Real.rpow_pos_of_pos (ha k) _
  have hle (k : ℕ) : b k ≤ 1 := by
    apply Real.rpow_le_one (ha k).le _ (by positivity)
    unfold a
    rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
    nlinarith
  have hp (n : ℕ) : 0 < sierpinskiProduct n :=
    mul_pos (by norm_num) (Finset.prod_pos fun k _ => hb k)
  have hm : Antitone sierpinskiProduct := by
    apply antitone_nat_of_succ_le
    intro n
    unfold sierpinskiProduct
    rw [Finset.prod_range_succ, ← mul_assoc]
    exact mul_le_of_le_one_right (hp n).le (hle n)
  have hd : BddBelow (Set.range sierpinskiProduct) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hp n).le
  refine ⟨_, tendsto_atTop_ciInf hm hd, (ciInf_le hd 3).trans_lt ?_⟩
  have hpow (x y : ℝ) (hx : 0 ≤ x) (m : ℕ) (hy : y * 12 = m) :
      (x ^ y) ^ (12 : ℕ) = x ^ m := by
    rw [← Real.rpow_mul_natCast hx]
    norm_num
    rw [hy, Real.rpow_natCast]
  apply (pow_lt_pow_iff_left₀ (hp 3).le (by norm_num) (by decide : (12 : ℕ) ≠ 0)).mp
  unfold sierpinskiProduct
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
  norm_num only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  rw [mul_pow, mul_pow, mul_pow, hpow _ _ (by positivity) 6 (by norm_num),
    hpow _ _ (by positivity) 4 (by norm_num), hpow _ _ (by positivity) 3 (by norm_num)]
  norm_num

theorem gamma_quarter_le : Real.Gamma (1 / 4) ^ 4 ≤ 64 * Real.pi := by
  have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
    (s := 1) (t := 3 / 2) (a := 1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (1 / 2 : ℝ) * 1 + 1 / 2 * (3 / 2) = 1 / 4 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one, Real.one_rpow, one_mul,
    show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow] at h
  have hq : Real.Gamma (1 / 4) ≤ 4 * Real.sqrt (1 / 2 * Real.sqrt Real.pi) := by
    linarith
  calc
    _ ≤ (4 * Real.sqrt (1 / 2 * Real.sqrt Real.pi)) ^ 4 :=
      pow_le_pow_left₀ (Real.Gamma_pos_of_pos (by norm_num)).le hq _
    _ = 64 * Real.pi := by
      rw [mul_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul (Real.sqrt _), Real.sq_sqrt (by positivity),
        mul_pow, Real.sq_sqrt Real.pi_pos.le]
      norm_num
      ring

theorem euler_lower : (0.5615 : ℝ) < Real.eulerMascheroniConstant := by
  apply lt_trans _ (Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 31)
  unfold Real.eulerMascheroniSeq
  have hh : (harmonic 31 : ℝ) > 4.02724519 := by
    rw [harmonic_succ 30, harmonic_succ 29, harmonic_succ 28, harmonic_succ 27, harmonic_succ 26,
      harmonic_succ 25, harmonic_succ 24, harmonic_succ 23, harmonic_succ 22, harmonic_succ 21,
      harmonic_succ 20, harmonic_succ 19, harmonic_succ 18, harmonic_succ 17, harmonic_succ 16,
      harmonic_succ 15, harmonic_succ 14, harmonic_succ 13, harmonic_succ 12, harmonic_succ 11,
      harmonic_succ 10, harmonic_succ 9, harmonic_succ 8, harmonic_succ 7, harmonic_succ 6,
      harmonic_succ 5, harmonic_succ 4, harmonic_succ 3, harmonic_succ 2, harmonic_succ 1,
      harmonic_succ 0]
    norm_num [harmonic_zero]
  rw [show (↑(31 : ℕ) : ℝ) + 1 = 2 ^ (5 : ℕ) by norm_num, Real.log_pow]
  push_cast
  linarith [Real.log_two_lt_d9]

theorem log_pi_quarter : (-0.2568 : ℝ) < Real.log (Real.pi / 4) := by
  have h : Real.sqrt (4 / Real.pi) < 1.1284 := by
    rw [Real.sqrt_lt (by positivity) (by norm_num)]
    rw [div_lt_iff₀ Real.pi_pos]
    linarith [Real.pi_gt_d4]
  have hl := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt (4 / Real.pi) by positivity)
  rw [show (4 : ℝ) / Real.pi = (Real.pi / 4)⁻¹ by rw [inv_div]] at h
  rw [Real.log_sqrt (by positivity), show (4 : ℝ) / Real.pi = (Real.pi / 4)⁻¹ by rw [inv_div], Real.log_inv] at hl
  linarith

theorem K_lower : 1.9 < sierpinskiK := by
  have hg : 0 < Real.Gamma (1 / 4) ^ 4 :=
    pow_pos (Real.Gamma_pos_of_pos (by norm_num)) _
  have h : (Real.pi / 4) ^ 2 ≤ 4 * Real.pi ^ 3 / Real.Gamma (1 / 4) ^ 4 := by
    calc
      _ = 4 * Real.pi ^ 3 / (64 * Real.pi) := by field_simp [Real.pi_ne_zero]; norm_num
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hg gamma_quarter_le
  have hl := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at hl
  push_cast at hl
  unfold sierpinskiK
  calc
    (1.9 : ℝ) < 3.1415 * 0.6094 := by norm_num
    _ ≤ _ := mul_le_mul Real.pi_gt_d4.le (by linarith [log_pi_quarter, euler_lower])
      (by norm_num) Real.pi_pos.le

theorem part1 : ∃ L : ℝ, Tendsto sierpinskiProduct atTop (𝓝 L) ∧
    L < 1.851 ∧ 1.9 < sierpinskiK ∧ L ≠ sierpinskiK := by
  obtain ⟨L, ht, hl⟩ := product_limit
  exact ⟨L, ht, hl, K_lower, (hl.trans ((by norm_num : (1.851 : ℝ) < 1.9).trans K_lower)).ne⟩

end W452674

theorem OMA.solution : type_of% @OMA.S_mo_452674_c2.main :=
  ⟨W452674.part1, fun e he h0 => W452674.part2 e he h0,
    fun e he h0 => W452674.part3 e he h0, W452674.part4⟩
