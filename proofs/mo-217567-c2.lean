import OMAStatements.S_mo_217567_c2

namespace OMA.P_mo_217567_c2

open OMA.S_mo_217567_c2

private def ff (a : ℝ) (m : ℕ) : ℝ :=
  ∏ j ∈ Finset.range m, (a - j)

private def B (δ : ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range (2 * k), (δ + (j + 1 : ℕ))

private def G (δ : ℝ) (k : ℕ) (a : ℝ) : ℝ :=
  (∏ j ∈ Finset.range (2 * k), (a - (j + 1 : ℕ))) - B δ k

private lemma ff_succ (a : ℝ) (m : ℕ) : ff a (m + 1) = ff a m * (a - m) := by
  simp [ff, Finset.prod_range_succ]

private lemma ff_odd_eq (a : ℝ) (k : ℕ) :
    ff a (2 * k + 1) = a * ∏ j ∈ Finset.range (2 * k), (a - (j + 1 : ℕ)) := by
  simp only [ff, Finset.prod_range_succ']
  push_cast
  ring

private lemma ff_neg_odd (δ : ℝ) (k : ℕ) :
    ff (-δ) (2 * k + 1) = -δ * B δ k := by
  rw [ff_odd_eq]
  simp only [B]
  have hprod : ∏ j ∈ Finset.range (2 * k), (-δ - (j + 1 : ℕ)) =
      ∏ j ∈ Finset.range (2 * k), (-(δ + (j + 1 : ℕ))) :=
    Finset.prod_congr rfl fun j _ => by ring
  rw [hprod, Finset.prod_neg, Finset.card_range, Even.neg_one_pow (even_two_mul k), one_mul]

private lemma ff_sub_B (δ a : ℝ) (k : ℕ) :
    ff a (2 * k + 1) - B δ k * a = a * G δ k a := by
  rw [ff_odd_eq, G]; ring

private lemma abs_ff_le (a : ℝ) (m : ℕ) :
    |ff a m| ≤ (|a| + m) ^ m := by
  unfold ff
  rw [Finset.abs_prod]
  calc ∏ j ∈ Finset.range m, |a - j|
      ≤ ∏ _j ∈ Finset.range m, (|a| + m) := by
        apply Finset.prod_le_prod
        · intro j _; exact abs_nonneg _
        · intro j hj
          have hjm : (j : ℝ) ≤ m := by exact_mod_cast (Finset.mem_range.mp hj).le
          calc |a - j| ≤ |a| + |(j : ℝ)| := abs_sub _ _
            _ = |a| + j := by congr 1; exact abs_of_nonneg (Nat.cast_nonneg j)
            _ ≤ |a| + m := by linarith
    _ = (|a| + m) ^ m := by simp

private lemma pow_mul_five_sixths_le (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    t ^ n * (5 / 6 : ℝ) ^ t ≤ (n.factorial : ℝ) / (Real.log (6 / 5 : ℝ)) ^ n := by
  have hα : 0 < Real.log (6 / 5 : ℝ) := Real.log_pos (by norm_num)
  have hnonneg : 0 ≤ t * Real.log (6 / 5 : ℝ) := mul_nonneg ht hα.le
  have hexp : (t * Real.log (6 / 5 : ℝ)) ^ n / (n.factorial : ℝ) ≤ Real.exp (t * Real.log (6 / 5 : ℝ)) :=
    Real.pow_div_factorial_le_exp _ hnonneg n
  have hrew : Real.exp (t * Real.log (6 / 5 : ℝ)) = (6 / 5 : ℝ) ^ t := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 6 / 5), mul_comm]
  rw [hrew] at hexp
  have hinv : (5 / 6 : ℝ) ^ t = ((6 / 5 : ℝ) ^ t)⁻¹ := by
    rw [← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 6 / 5)]
    norm_num
  have hpos_r : 0 < (6 / 5 : ℝ) ^ t := Real.rpow_pos_of_pos (by norm_num) t
  have hfact_pos : (0 : ℝ) < n.factorial := by positivity
  have hαn_pos : 0 < (Real.log (6 / 5 : ℝ)) ^ n := pow_pos hα n
  rw [hinv, mul_inv_le_iff₀ hpos_r]
  rw [div_le_iff₀ hfact_pos] at hexp
  rw [mul_pow] at hexp
  rw [div_mul_eq_mul_div, le_div_iff₀ hαn_pos]
  linarith

private lemma term_bound_const (δ : ℝ) (hδ : 0 < δ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t y : ℝ), 0 < t → y ∈ Set.Ioo (3 / 8 : ℝ) (5 / 8 : ℝ) →
      |ff (t - δ) m * (y ^ (t - δ - m) - (-1 : ℝ) ^ m * (1 - y) ^ (t - δ - m))| ≤
        C * (3 / 4 : ℝ) ^ t := by
  set α := Real.log (6 / 5 : ℝ)
  set C1 : ℝ := (2 : ℝ) ^ m * ((m.factorial : ℝ) / α ^ m + (δ + m) ^ m)
  set C : ℝ := 2 * (8 / 3 : ℝ) ^ (δ + m) * C1
  refine ⟨C, by
    have hα : 0 < α := Real.log_pos (by norm_num)
    positivity, ?_⟩
  intro t y ht hy
  have hy0 : 0 < y := by linarith [hy.1]
  have hy1 : 0 < 1 - y := by linarith [hy.2]
  have hpow_bd : ∀ z : ℝ, 3 / 8 ≤ z → z ≤ 5 / 8 →
      z ^ (t - δ - m) ≤ (8 / 3 : ℝ) ^ (δ + m) * (5 / 6 : ℝ) ^ t * (3 / 4 : ℝ) ^ t := by
    intro z hz0 hz1
    have hzpos : 0 < z := by linarith
    have hsplit : z ^ (t - δ - m) = z ^ t * z ^ (-(δ + m)) := by
      rw [← Real.rpow_add hzpos]
      congr 1; ring
    rw [hsplit]
    have h1 : z ^ t ≤ (5 / 8 : ℝ) ^ t :=
      Real.rpow_le_rpow hzpos.le hz1 ht.le
    have h2 : z ^ (-(δ + m)) ≤ (8 / 3 : ℝ) ^ (δ + m) := by
      rw [Real.rpow_neg hzpos.le, ← Real.inv_rpow hzpos.le]
      apply Real.rpow_le_rpow (inv_nonneg.mpr hzpos.le)
      · rw [inv_le_iff_one_le_mul₀ hzpos]; linarith
      · positivity
    have h3 : (5 / 8 : ℝ) ^ t = (5 / 6 : ℝ) ^ t * (3 / 4 : ℝ) ^ t := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    calc z ^ t * z ^ (-(δ + m))
        ≤ (5 / 8 : ℝ) ^ t * (8 / 3 : ℝ) ^ (δ + m) :=
          mul_le_mul h1 h2 (Real.rpow_nonneg hzpos.le _) (Real.rpow_nonneg (by norm_num) _)
      _ = (8 / 3 : ℝ) ^ (δ + m) * (5 / 6 : ℝ) ^ t * (3 / 4 : ℝ) ^ t := by
          rw [h3]; ring
  have hdiff_bd : |y ^ (t - δ - m) - (-1 : ℝ) ^ m * (1 - y) ^ (t - δ - m)| ≤
      2 * (8 / 3 : ℝ) ^ (δ + m) * (5 / 6 : ℝ) ^ t * (3 / 4 : ℝ) ^ t := by
    have hA : y ^ (t - δ - m) ≤ (8 / 3 : ℝ) ^ (δ + m) * (5 / 6 : ℝ) ^ t * (3 / 4 : ℝ) ^ t :=
      hpow_bd y hy.1.le hy.2.le
    have hB : (1 - y) ^ (t - δ - m) ≤ (8 / 3 : ℝ) ^ (δ + m) * (5 / 6 : ℝ) ^ t * (3 / 4 : ℝ) ^ t :=
      hpow_bd (1 - y) (by linarith [hy.2]) (by linarith [hy.1])
    calc |y ^ (t - δ - m) - (-1 : ℝ) ^ m * (1 - y) ^ (t - δ - m)|
        ≤ |y ^ (t - δ - m)| + |(-1 : ℝ) ^ m * (1 - y) ^ (t - δ - m)| := abs_sub _ _
      _ = y ^ (t - δ - m) + (1 - y) ^ (t - δ - m) := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (Real.rpow_nonneg hy0.le _),
            abs_of_nonneg (Real.rpow_nonneg hy1.le _)]
      _ ≤ 2 * (8 / 3 : ℝ) ^ (δ + m) * (5 / 6 : ℝ) ^ t * (3 / 4 : ℝ) ^ t := by linarith
  have hff_bd : |ff (t - δ) m| * (5 / 6 : ℝ) ^ t ≤ C1 := by
    have h1 : |ff (t - δ) m| ≤ (t + δ + m) ^ m := by
      refine (abs_ff_le (t - δ) m).trans ?_
      apply pow_le_pow_left₀ (by positivity)
      have : |t - δ| ≤ t + δ := by
        calc |t - δ| ≤ |t| + |δ| := abs_sub _ _
          _ = t + δ := by rw [abs_of_pos ht, abs_of_pos hδ]
      linarith
    have h2 : (t + δ + m) ^ m ≤ (2 : ℝ) ^ m * (t ^ m + (δ + m) ^ m) := by
      have hmax : t + δ + m ≤ 2 * max t (δ + m) := by
        linarith [le_max_left t (δ + m), le_max_right t (δ + m)]
      calc (t + δ + m) ^ m
          ≤ (2 * max t (δ + m)) ^ m := pow_le_pow_left₀ (by linarith [ht, hδ, Nat.cast_nonneg (α := ℝ) m]) hmax m
        _ = (2 : ℝ) ^ m * (max t (δ + m)) ^ m := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ m * (t ^ m + (δ + m) ^ m) := by
            gcongr
            rcases le_total t (δ + m) with h | h
            · rw [max_eq_right h]; linarith [pow_nonneg ht.le m]
            · rw [max_eq_left h]; linarith [pow_nonneg (by positivity : 0 ≤ δ + m) m]
    have h3 : (5 / 6 : ℝ) ^ t ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) ht.le
    have h4 : t ^ m * (5 / 6 : ℝ) ^ t ≤ (m.factorial : ℝ) / α ^ m :=
      pow_mul_five_sixths_le m t ht.le
    have h5 : (δ + m) ^ m * (5 / 6 : ℝ) ^ t ≤ (δ + m) ^ m :=
      mul_le_of_le_one_right (by positivity) h3
    calc |ff (t - δ) m| * (5 / 6 : ℝ) ^ t
        ≤ (2 : ℝ) ^ m * (t ^ m + (δ + m) ^ m) * (5 / 6 : ℝ) ^ t :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (Real.rpow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ m * (t ^ m * (5 / 6 : ℝ) ^ t + (δ + m) ^ m * (5 / 6 : ℝ) ^ t) := by ring
      _ ≤ (2 : ℝ) ^ m * ((m.factorial : ℝ) / α ^ m + (δ + m) ^ m) := by
          gcongr
  rw [abs_mul]
  calc |ff (t - δ) m| * |y ^ (t - δ - m) - (-1 : ℝ) ^ m * (1 - y) ^ (t - δ - m)|
      ≤ |ff (t - δ) m| * (2 * (8 / 3 : ℝ) ^ (δ + m) * (5 / 6 : ℝ) ^ t * (3 / 4 : ℝ) ^ t) :=
        mul_le_mul_of_nonneg_left hdiff_bd (abs_nonneg _)
    _ = 2 * (8 / 3 : ℝ) ^ (δ + m) * (|ff (t - δ) m| * (5 / 6 : ℝ) ^ t) * (3 / 4 : ℝ) ^ t := by ring
    _ ≤ 2 * (8 / 3 : ℝ) ^ (δ + m) * C1 * (3 / 4 : ℝ) ^ t := by gcongr
    _ = C * (3 / 4 : ℝ) ^ t := rfl

private lemma hasDerivAt_basis (a : ℝ) (m : ℕ) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt
      (fun y => ff a m * (y ^ (a - m) - (-1 : ℝ) ^ m * (1 - y) ^ (a - m)))
      (ff a (m + 1) * (x ^ (a - (m + 1 : ℕ)) - (-1 : ℝ) ^ (m + 1) * (1 - x) ^ (a - (m + 1 : ℕ)))) x := by
  have h1 : HasDerivAt (fun y : ℝ => y ^ (a - m)) ((a - m) * x ^ (a - m - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
  have h2a : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    have := (hasDerivAt_id x).const_sub (1 : ℝ)
    exact this
  have h2 : HasDerivAt (fun y : ℝ => (1 - y) ^ (a - m))
      ((a - m) * (1 - x) ^ (a - m - 1) * (-1)) x :=
    (Real.hasDerivAt_rpow_const (Or.inl (sub_pos.mpr hx1).ne')).comp x h2a
  have h3 : HasDerivAt
      (fun y => ff a m * (y ^ (a - m) - (-1 : ℝ) ^ m * (1 - y) ^ (a - m)))
      (ff a m * ((a - m) * x ^ (a - m - 1) - (-1 : ℝ) ^ m * ((a - m) * (1 - x) ^ (a - m - 1) * (-1)))) x :=
    (h1.sub (h2.const_mul ((-1 : ℝ) ^ m))).const_mul (ff a m)
  have hder : ff a m * ((a - m) * x ^ (a - m - 1) - (-1 : ℝ) ^ m * ((a - m) * (1 - x) ^ (a - m - 1) * (-1))) =
      ff a (m + 1) * (x ^ (a - (m + 1 : ℕ)) - (-1 : ℝ) ^ (m + 1) * (1 - x) ^ (a - (m + 1 : ℕ))) := by
    rw [ff_succ, pow_succ]
    have he : a - (m + 1 : ℕ) = a - m - 1 := by push_cast; ring
    rw [he]
    ring
  rw [← hder]
  exact h3

private lemma summable_ff_half (δ : ℝ) (hδ : 0 < δ) (Δ c : ℕ → ℝ)
    (hΔ : ∀ i, 0 < Δ i) (hc : ∀ i, 0 < c i)
    (hs : Summable (fun i => c i * (3 / 4 : ℝ) ^ Δ i)) (m : ℕ) :
    Summable (fun i => c i * (1 / 2 : ℝ) ^ Δ i * ff (Δ i - δ) m) := by
  set α := Real.log (6 / 5 : ℝ)
  set C1 : ℝ := (2 : ℝ) ^ m * ((m.factorial : ℝ) / α ^ m + (δ + m) ^ m)
  refine Summable.of_norm_bounded (hs.mul_left C1) fun i => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hc i),
    abs_of_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) _)]
  have hle : (1 / 2 : ℝ) ^ Δ i ≤ (5 / 6 : ℝ) ^ Δ i * (3 / 4 : ℝ) ^ Δ i := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    exact Real.rpow_le_rpow (by norm_num) (by norm_num) (hΔ i).le
  have hff_le : |ff (Δ i - δ) m| ≤ (2 : ℝ) ^ m * (Δ i ^ m + (δ + m) ^ m) := by
    have h1 : |ff (Δ i - δ) m| ≤ (Δ i + δ + m) ^ m := by
      refine (abs_ff_le (Δ i - δ) m).trans ?_
      apply pow_le_pow_left₀ (by positivity)
      have hsub_abs : |Δ i - δ| ≤ Δ i + δ := by
        calc |Δ i - δ| ≤ |Δ i| + |δ| := abs_sub _ _
          _ = Δ i + δ := by rw [abs_of_pos (hΔ i), abs_of_pos hδ]
      linarith
    refine h1.trans ?_
    have hmax : Δ i + δ + m ≤ 2 * max (Δ i) (δ + m) := by
      linarith [le_max_left (Δ i) (δ + m), le_max_right (Δ i) (δ + m)]
    calc (Δ i + δ + m) ^ m ≤ (2 * max (Δ i) (δ + m)) ^ m :=
          pow_le_pow_left₀ (by linarith [hΔ i, hδ, Nat.cast_nonneg (α := ℝ) m]) hmax m
      _ = (2 : ℝ) ^ m * (max (Δ i) (δ + m)) ^ m := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ m * (Δ i ^ m + (δ + m) ^ m) := by
          gcongr
          rcases le_total (Δ i) (δ + m) with h | h
          · rw [max_eq_right h]; linarith [pow_nonneg (hΔ i).le m]
          · rw [max_eq_left h]; linarith [pow_nonneg (by positivity : 0 ≤ δ + m) m]
  have hα : 0 < α := Real.log_pos (by norm_num)
  have h3 : (5 / 6 : ℝ) ^ Δ i ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (hΔ i).le
  have h4 := pow_mul_five_sixths_le m (Δ i) (hΔ i).le
  have h5 : (δ + m) ^ m * (5 / 6 : ℝ) ^ Δ i ≤ (δ + m) ^ m :=
    mul_le_of_le_one_right (by positivity) h3
  have hC1 : |ff (Δ i - δ) m| * (5 / 6 : ℝ) ^ Δ i ≤ C1 := by
    calc |ff (Δ i - δ) m| * (5 / 6 : ℝ) ^ Δ i
        ≤ (2 : ℝ) ^ m * (Δ i ^ m + (δ + m) ^ m) * (5 / 6 : ℝ) ^ Δ i :=
          mul_le_mul_of_nonneg_right hff_le (Real.rpow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ m * (Δ i ^ m * (5 / 6 : ℝ) ^ Δ i + (δ + m) ^ m * (5 / 6 : ℝ) ^ Δ i) := by ring
      _ ≤ C1 := mul_le_mul_of_nonneg_left (add_le_add h4 h5) (by positivity)
  have hci0 : 0 ≤ c i := (hc i).le
  have hr0 : 0 ≤ c i * (3 / 4 : ℝ) ^ Δ i := mul_nonneg hci0 (Real.rpow_nonneg (by norm_num) _)
  calc c i * (1 / 2 : ℝ) ^ Δ i * |ff (Δ i - δ) m|
      ≤ c i * ((5 / 6 : ℝ) ^ Δ i * (3 / 4 : ℝ) ^ Δ i) * |ff (Δ i - δ) m| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hci0) (abs_nonneg _)
    _ = (|ff (Δ i - δ) m| * (5 / 6 : ℝ) ^ Δ i) * (c i * (3 / 4 : ℝ) ^ Δ i) := by ring
    _ ≤ C1 * (c i * (3 / 4 : ℝ) ^ Δ i) := mul_le_mul_of_nonneg_right hC1 hr0

private lemma odd_sum_rule {δ : ℝ} {Δ c : ℕ → ℝ} {f : ℝ → ℝ}
    (h : IsCrossingSeries δ Δ c f) (k : ℕ) :
    ∑' i, c i * (1 / 2 : ℝ) ^ Δ i * ff (Δ i - δ) (2 * k + 1) = δ * B δ k := by
  obtain ⟨hδ, _, hΔ, hc, hhas, hsym⟩ := h
  have hs : Summable (fun i => c i * (3 / 4 : ℝ) ^ Δ i) :=
    (hhas (3 / 4) (by norm_num) (by norm_num)).summable
  let S : ℕ → ℝ → ℝ := fun m y =>
    ff (-δ) m * (y ^ (-δ - m) - (-1 : ℝ) ^ m * (1 - y) ^ (-δ - m)) +
      ∑' i, c i * (ff (Δ i - δ) m * (y ^ (Δ i - δ - m) - (-1 : ℝ) ^ m * (1 - y) ^ (Δ i - δ - m)))
  have hS0 : ∀ y ∈ Set.Ioo (3 / 8 : ℝ) (5 / 8 : ℝ), S 0 y = 0 := by
    intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    have hy1 : y < 1 := by linarith [hy.2]
    have h1y0 : 0 < 1 - y := by linarith
    have h1y1 : 1 - y < 1 := by linarith
    have hA : HasSum (fun i => c i * y ^ (Δ i - δ)) (f y - y ^ (-δ)) := by
      have hm := (hhas y hy0 hy1).mul_left (y ^ (-δ))
      have hfn : (fun i => y ^ (-δ) * (c i * y ^ Δ i)) = fun i => c i * y ^ (Δ i - δ) := by
        ext i
        rw [show y ^ (-δ) * (c i * y ^ Δ i) = c i * (y ^ (-δ) * y ^ Δ i) by ring,
          ← Real.rpow_add hy0]
        congr 2; ring
      have hval_eq : y ^ (-δ) * (y ^ δ * f y - 1) = f y - y ^ (-δ) := by
        rw [mul_sub, mul_one, ← mul_assoc, ← Real.rpow_add hy0]
        simp
      rw [hfn, hval_eq] at hm
      exact hm
    have hB : HasSum (fun i => c i * (1 - y) ^ (Δ i - δ)) (f (1 - y) - (1 - y) ^ (-δ)) := by
      have hm := (hhas (1 - y) h1y0 h1y1).mul_left ((1 - y) ^ (-δ))
      have hfn : (fun i => (1 - y) ^ (-δ) * (c i * (1 - y) ^ Δ i)) =
          fun i => c i * (1 - y) ^ (Δ i - δ) := by
        ext i
        rw [show (1 - y) ^ (-δ) * (c i * (1 - y) ^ Δ i) =
            c i * ((1 - y) ^ (-δ) * (1 - y) ^ Δ i) by ring, ← Real.rpow_add h1y0]
        congr 2; ring
      have hval_eq : (1 - y) ^ (-δ) * ((1 - y) ^ δ * f (1 - y) - 1) = f (1 - y) - (1 - y) ^ (-δ) := by
        rw [mul_sub, mul_one, ← mul_assoc, ← Real.rpow_add h1y0]
        simp
      rw [hfn, hval_eq] at hm
      exact hm
    have hsub := hA.sub hB
    simp only [S, ff, Finset.prod_range_zero, Nat.cast_zero, sub_zero, pow_zero, one_mul]
    have hts : (∑' i, c i * (y ^ (Δ i - δ) - (1 - y) ^ (Δ i - δ))) =
        (f y - y ^ (-δ)) - (f (1 - y) - (1 - y) ^ (-δ)) := by
      have heq : (fun i => c i * (y ^ (Δ i - δ) - (1 - y) ^ (Δ i - δ))) =
          fun i => c i * y ^ (Δ i - δ) - c i * (1 - y) ^ (Δ i - δ) := by ext i; ring
      rw [heq]; exact hsub.tsum_eq
    rw [hts, hsym y hy0 hy1]
    ring
  have hSm : ∀ m : ℕ, ∀ y ∈ Set.Ioo (3 / 8 : ℝ) (5 / 8 : ℝ), S m y = 0 := by
    intro m
    induction m with
    | zero => exact hS0
    | succ m ih =>
      intro x hx
      obtain ⟨C, _, hC⟩ := term_bound_const δ hδ (m + 1)
      have hsumm_m : Summable (fun i =>
          c i * (ff (Δ i - δ) m * (x ^ (Δ i - δ - m) - (-1 : ℝ) ^ m * (1 - x) ^ (Δ i - δ - m)))) := by
        obtain ⟨C0, _, hC0⟩ := term_bound_const δ hδ m
        refine Summable.of_norm_bounded (hs.mul_left C0) fun i => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hc i)]
        have := hC0 (Δ i) x (hΔ i) hx
        nlinarith [hc i]
      have hts_deriv : HasDerivAt
          (fun y => ∑' i, c i * (ff (Δ i - δ) m * (y ^ (Δ i - δ - m) - (-1 : ℝ) ^ m * (1 - y) ^ (Δ i - δ - m))))
          (∑' i, c i * (ff (Δ i - δ) (m + 1) * (x ^ (Δ i - δ - (m + 1 : ℕ)) - (-1 : ℝ) ^ (m + 1) * (1 - x) ^ (Δ i - δ - (m + 1 : ℕ))))) x :=
        hasDerivAt_tsum_of_isPreconnected (hs.mul_left C) isOpen_Ioo isPreconnected_Ioo
          (fun i y hy => (hasDerivAt_basis (Δ i - δ) m y (by linarith [hy.1]) (by linarith [hy.2])).const_mul (c i))
          (fun i y hy => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hc i)]
            have := hC (Δ i) y (hΔ i) hy
            nlinarith [hc i])
          hx hsumm_m hx
      have hS_deriv : HasDerivAt (S m) (S (m + 1) x) x :=
        (hasDerivAt_basis (-δ) m x (by linarith [hx.1]) (by linarith [hx.2])).add hts_deriv
      have hzero_deriv : HasDerivAt (S m) 0 x := by
        refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
        exact ih y hy
      exact hS_deriv.unique hzero_deriv
  have hval := hSm (2 * k + 1) (1 / 2) (by constructor <;> norm_num)
  have hneg1 : (-1 : ℝ) ^ (2 * k + 1) = -1 := Odd.neg_one_pow (odd_two_mul_add_one k)
  have hhalf_eq : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  have hval' : ff (-δ) (2 * k + 1) * (2 * (1 / 2 : ℝ) ^ (-δ - (2 * k + 1 : ℕ))) +
      ∑' i, c i * (ff (Δ i - δ) (2 * k + 1) *
        (2 * (1 / 2 : ℝ) ^ (Δ i - δ - (2 * k + 1 : ℕ)))) = 0 := by
    have := hval
    simp only [S, hneg1, hhalf_eq] at this
    convert this using 1
    congr 1
    · ring
    · congr 1; ext i; ring
  set K : ℝ := 2 * (1 / 2 : ℝ) ^ (-δ - (2 * k + 1 : ℕ))
  have hKpos : 0 < K := by positivity
  have hfactor : ∀ i,
      c i * (ff (Δ i - δ) (2 * k + 1) *
        (2 * (1 / 2 : ℝ) ^ (Δ i - δ - (2 * k + 1 : ℕ)))) =
      K * (c i * (1 / 2 : ℝ) ^ Δ i * ff (Δ i - δ) (2 * k + 1)) := by
    intro i
    have hsp : (1 / 2 : ℝ) ^ (Δ i - δ - (2 * k + 1 : ℕ)) =
        (1 / 2 : ℝ) ^ (-δ - (2 * k + 1 : ℕ)) * (1 / 2 : ℝ) ^ Δ i := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2)]
      congr 1; ring
    rw [hsp]; simp only [K]; ring
  simp_rw [hfactor] at hval'
  rw [tsum_mul_left] at hval'
  have hKeq : K * (ff (-δ) (2 * k + 1) + ∑' i, c i * (1 / 2 : ℝ) ^ Δ i * ff (Δ i - δ) (2 * k + 1)) = 0 := by
    calc K * (ff (-δ) (2 * k + 1) + ∑' i, c i * (1 / 2 : ℝ) ^ Δ i * ff (Δ i - δ) (2 * k + 1))
        = ff (-δ) (2 * k + 1) * K + K * ∑' i, c i * (1 / 2 : ℝ) ^ Δ i * ff (Δ i - δ) (2 * k + 1) := by ring
      _ = 0 := hval'
  have hsum0 : ff (-δ) (2 * k + 1) + ∑' i, c i * (1 / 2 : ℝ) ^ Δ i * ff (Δ i - δ) (2 * k + 1) = 0 :=
    (mul_eq_zero.mp hKeq).resolve_left hKpos.ne'
  rw [ff_neg_odd] at hsum0
  linarith

private lemma summable_G {δ : ℝ} {Δ c : ℕ → ℝ} {f : ℝ → ℝ}
    (h : IsCrossingSeries δ Δ c f) (k : ℕ) :
    Summable (fun i => c i * (1 / 2 : ℝ) ^ Δ i * ((Δ i - δ) * G δ k (Δ i - δ))) := by
  have hs : Summable (fun i => c i * (3 / 4 : ℝ) ^ Δ i) :=
    (h.2.2.2.2.1 (3 / 4) (by norm_num) (by norm_num)).summable
  have hs1 := summable_ff_half δ h.1 Δ c h.2.2.1 h.2.2.2.1 hs (2 * k + 1)
  have hs0 := (summable_ff_half δ h.1 Δ c h.2.2.1 h.2.2.2.1 hs 1).mul_left (B δ k)
  refine (hs1.sub hs0).congr fun i => ?_
  have hff1 : ff (Δ i - δ) 1 = Δ i - δ := by simp [ff]
  rw [hff1, ← ff_sub_B δ (Δ i - δ) k]
  ring

private lemma G_sum_zero {δ : ℝ} {Δ c : ℕ → ℝ} {f : ℝ → ℝ}
    (h : IsCrossingSeries δ Δ c f) (k : ℕ) :
    ∑' i, c i * (1 / 2 : ℝ) ^ Δ i * ((Δ i - δ) * G δ k (Δ i - δ)) = 0 := by
  have hs : Summable (fun i => c i * (3 / 4 : ℝ) ^ Δ i) :=
    (h.2.2.2.2.1 (3 / 4) (by norm_num) (by norm_num)).summable
  have hs1 := summable_ff_half δ h.1 Δ c h.2.2.1 h.2.2.2.1 hs (2 * k + 1)
  have hs0 := (summable_ff_half δ h.1 Δ c h.2.2.1 h.2.2.2.1 hs 1).mul_left (B δ k)
  have h1 := odd_sum_rule h k
  have h0 := odd_sum_rule h 0
  simp only [mul_zero, zero_add, B, Finset.prod_range_zero, mul_one] at h0
  have heq : (fun i => c i * (1 / 2 : ℝ) ^ Δ i * ((Δ i - δ) * G δ k (Δ i - δ))) =
      fun i => c i * (1 / 2 : ℝ) ^ Δ i * ff (Δ i - δ) (2 * k + 1) -
        B δ k * (c i * (1 / 2 : ℝ) ^ Δ i * ff (Δ i - δ) 1) := by
    ext i
    have hff1 : ff (Δ i - δ) 1 = Δ i - δ := by simp [ff]
    rw [hff1, ← ff_sub_B δ (Δ i - δ) k]
    ring
  rw [heq, hs1.tsum_sub hs0, tsum_mul_left, h1, h0]
  ring

private lemma p0_pos (u : ℝ) (hu : 0 ≤ u) :
    0 < (319874031 / 500000 : ℝ) * u ^ 0 + (357069711 / 12500 : ℝ) * u ^ 1 + (10401863 / 1000 : ℝ) * u ^ 2 + (-7566 / 25 : ℝ) * u ^ 3 + (-2167 / 10 : ℝ) * u ^ 4 + (-36 / 5 : ℝ) * u ^ 5 + (2 / 1 : ℝ) * u ^ 6 := by
  by_cases h1 : u ≤ 5
  · have hEq : ((319874031 / 500000 : ℝ) * u ^ 0 + (357069711 / 12500 : ℝ) * u ^ 1 + (10401863 / 1000 : ℝ) * u ^ 2 + (-7566 / 25 : ℝ) * u ^ 3 + (-2167 / 10 : ℝ) * u ^ 4 + (-36 / 5 : ℝ) * u ^ 5 + (2 / 1 : ℝ) * u ^ 6) =
      (319874031 / 7812500000 : ℝ) * u ^ 0 * (5 - u) ^ 6 +
      (36666593193 / 3906250000 : ℝ) * u ^ 1 * (5 - u) ^ 5 +
      (98378221793 / 1562500000 : ℝ) * u ^ 2 * (5 - u) ^ 4 +
      (61085752631 / 390625000 : ℝ) * u ^ 3 * (5 - u) ^ 3 +
      (274922701493 / 1562500000 : ℝ) * u ^ 4 * (5 - u) ^ 2 +
      (337824802593 / 3906250000 : ℝ) * u ^ 5 * (5 - u) ^ 1 +
      (119498353731 / 7812500000 : ℝ) * u ^ 6 * (5 - u) ^ 0 := by ring
    rw [hEq]
    have h0 : 0 ≤ 5 - u := by linarith
    by_cases hz : u = 0
    · subst hz; norm_num
    · have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm hz)
      positivity
  · push Not at h1
    by_cases h2 : u ≤ 10
    · have hEq : ((319874031 / 500000 : ℝ) * u ^ 0 + (357069711 / 12500 : ℝ) * u ^ 1 + (10401863 / 1000 : ℝ) * u ^ 2 + (-7566 / 25 : ℝ) * u ^ 3 + (-2167 / 10 : ℝ) * u ^ 4 + (-36 / 5 : ℝ) * u ^ 5 + (2 / 1 : ℝ) * u ^ 6) =
        (119498353731 / 7812500000 : ℝ) * (u - 5) ^ 0 * (10 - u) ^ 6 +
      (379165319793 / 3906250000 : ℝ) * (u - 5) ^ 1 * (10 - u) ^ 5 +
      (357603735893 / 1562500000 : ℝ) * (u - 5) ^ 2 * (10 - u) ^ 4 +
      (93447269831 / 390625000 : ℝ) * (u - 5) ^ 3 * (10 - u) ^ 3 +
      (155992290593 / 1562500000 : ℝ) * (u - 5) ^ 4 * (10 - u) ^ 2 +
      (56499179193 / 3906250000 : ℝ) * (u - 5) ^ 5 * (10 - u) ^ 1 +
      (68420908431 / 7812500000 : ℝ) * (u - 5) ^ 6 * (10 - u) ^ 0 := by ring
      rw [hEq]
      have h0 : 0 ≤ u - 5 := by linarith
      have h3 : 0 ≤ 10 - u := by linarith
      have hp : 0 < u - 5 := by linarith
      positivity
    · push Not at h2
      have hEq : ((319874031 / 500000 : ℝ) * u ^ 0 + (357069711 / 12500 : ℝ) * u ^ 1 + (10401863 / 1000 : ℝ) * u ^ 2 + (-7566 / 25 : ℝ) * u ^ 3 + (-2167 / 10 : ℝ) * u ^ 4 + (-36 / 5 : ℝ) * u ^ 5 + (2 / 1 : ℝ) * u ^ 6) =
        (68420908431 / 500000 : ℝ) * (u - 10) ^ 0 +
      (1487635461 / 12500 : ℝ) * (u - 10) ^ 1 +
      (99302663 / 1000 : ℝ) * (u - 10) ^ 2 +
      (595734 / 25 : ℝ) * (u - 10) ^ 3 +
      (24233 / 10 : ℝ) * (u - 10) ^ 4 +
      (564 / 5 : ℝ) * (u - 10) ^ 5 +
      (2 / 1 : ℝ) * (u - 10) ^ 6 := by ring
      rw [hEq]
      have h0 : 0 ≤ u - 10 := by linarith
      positivity

private lemma p1_pos (u : ℝ) (hu : 0 ≤ u) :
    0 < (217702659 / 50000 : ℝ) * u ^ 0 + (23875407 / 500 : ℝ) * u ^ 1 + (439333 / 50 : ℝ) * u ^ 2 + (-990 / 1 : ℝ) * u ^ 3 + (-113 / 1 : ℝ) * u ^ 4 + (12 / 1 : ℝ) * u ^ 5 := by
  by_cases h1 : u ≤ 8
  · have hEq : ((217702659 / 50000 : ℝ) * u ^ 0 + (23875407 / 500 : ℝ) * u ^ 1 + (439333 / 50 : ℝ) * u ^ 2 + (-990 / 1 : ℝ) * u ^ 3 + (-113 / 1 : ℝ) * u ^ 4 + (12 / 1 : ℝ) * u ^ 5) =
      (217702659 / 1638400000 : ℝ) * u ^ 0 * (8 - u) ^ 5 +
      (4037767779 / 327680000 : ℝ) * u ^ 1 * (8 - u) ^ 4 +
      (10669564099 / 163840000 : ℝ) * u ^ 2 * (8 - u) ^ 3 +
      (17578691619 / 163840000 : ℝ) * u ^ 3 * (8 - u) ^ 2 +
      (17602270339 / 327680000 : ℝ) * u ^ 4 * (8 - u) ^ 1 +
      (18609740259 / 1638400000 : ℝ) * u ^ 5 * (8 - u) ^ 0 := by ring
    rw [hEq]
    have h0 : 0 ≤ 8 - u := by linarith
    by_cases hz : u = 0
    · subst hz; norm_num
    · have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm hz)
      positivity
  · push Not at h1
    have hEq : ((217702659 / 50000 : ℝ) * u ^ 0 + (23875407 / 500 : ℝ) * u ^ 1 + (439333 / 50 : ℝ) * u ^ 2 + (-990 / 1 : ℝ) * u ^ 3 + (-113 / 1 : ℝ) * u ^ 4 + (12 / 1 : ℝ) * u ^ 5) =
      (18609740259 / 50000 : ℝ) * (u - 8) ^ 0 +
      (6296687 / 500 : ℝ) * (u - 8) ^ 1 +
      (153733 / 50 : ℝ) * (u - 8) ^ 2 +
      (3074 / 1 : ℝ) * (u - 8) ^ 3 +
      (367 / 1 : ℝ) * (u - 8) ^ 4 +
      (12 / 1 : ℝ) * (u - 8) ^ 5 := by ring
    rw [hEq]
    have h0 : 0 ≤ u - 8 := by linarith
    positivity

private lemma p2_pos (u : ℝ) (hu : 0 ≤ u) :
    0 < (56933543 / 10000 : ℝ) * u ^ 0 + (3477881 / 125 : ℝ) * u ^ 1 + (83649 / 50 : ℝ) * u ^ 2 + (-1956 / 5 : ℝ) * u ^ 3 + (23 / 1 : ℝ) * u ^ 4 := by
  by_cases h1 : u ≤ 8
  · have hEq : ((56933543 / 10000 : ℝ) * u ^ 0 + (3477881 / 125 : ℝ) * u ^ 1 + (83649 / 50 : ℝ) * u ^ 2 + (-1956 / 5 : ℝ) * u ^ 3 + (23 / 1 : ℝ) * u ^ 4) =
      (56933543 / 40960000 : ℝ) * u ^ 0 * (8 - u) ^ 4 +
      (613394503 / 10240000 : ℝ) * u ^ 1 * (8 - u) ^ 3 +
      (4044919989 / 20480000 : ℝ) * u ^ 2 * (8 - u) ^ 2 +
      (1760934023 / 10240000 : ℝ) * u ^ 3 * (8 - u) ^ 1 +
      (2292620583 / 40960000 : ℝ) * u ^ 4 * (8 - u) ^ 0 := by ring
    rw [hEq]
    have h0 : 0 ≤ 8 - u := by linarith
    by_cases hz : u = 0
    · subst hz; norm_num
    · have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm hz)
      positivity
  · push Not at h1
    have hEq : ((56933543 / 10000 : ℝ) * u ^ 0 + (3477881 / 125 : ℝ) * u ^ 1 + (83649 / 50 : ℝ) * u ^ 2 + (-1956 / 5 : ℝ) * u ^ 3 + (23 / 1 : ℝ) * u ^ 4) =
      (2292620583 / 10000 : ℝ) * (u - 8) ^ 0 +
      (3323041 / 125 : ℝ) * (u - 8) ^ 1 +
      (55809 / 50 : ℝ) * (u - 8) ^ 2 +
      (1724 / 5 : ℝ) * (u - 8) ^ 3 +
      (23 / 1 : ℝ) * (u - 8) ^ 4 := by ring
    rw [hEq]
    have h0 : 0 ≤ u - 8 := by linarith
    positivity

private lemma p3_pos (u : ℝ) (hu : 0 ≤ u) :
    0 < (672647 / 250 : ℝ) * u ^ 0 + (171509 / 25 : ℝ) * u ^ 1 + (-318 / 5 : ℝ) * u ^ 2 + (12 / 1 : ℝ) * u ^ 3 := by
  by_cases h1 : u ≤ 8
  · have hEq : ((672647 / 250 : ℝ) * u ^ 0 + (171509 / 25 : ℝ) * u ^ 1 + (-318 / 5 : ℝ) * u ^ 2 + (12 / 1 : ℝ) * u ^ 3) =
      (672647 / 128000 : ℝ) * u ^ 0 * (8 - u) ^ 3 +
      (15738661 / 128000 : ℝ) * u ^ 1 * (8 - u) ^ 2 +
      (28441781 / 128000 : ℝ) * u ^ 2 * (8 - u) ^ 1 +
      (14911767 / 128000 : ℝ) * u ^ 3 * (8 - u) ^ 0 := by ring
    rw [hEq]
    have h0 : 0 ≤ 8 - u := by linarith
    by_cases hz : u = 0
    · subst hz; norm_num
    · have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm hz)
      positivity
  · push Not at h1
    have hEq : ((672647 / 250 : ℝ) * u ^ 0 + (171509 / 25 : ℝ) * u ^ 1 + (-318 / 5 : ℝ) * u ^ 2 + (12 / 1 : ℝ) * u ^ 3) =
      (14911767 / 250 : ℝ) * (u - 8) ^ 0 +
      (203669 / 25 : ℝ) * (u - 8) ^ 1 +
      (1122 / 5 : ℝ) * (u - 8) ^ 2 +
      (12 / 1 : ℝ) * (u - 8) ^ 3 := by ring
    rw [hEq]
    have h0 : 0 ≤ u - 8 := by linarith
    positivity

private lemma univ_poly_pos (δ u : ℝ) (hδ : 0 < δ) (hu : 0 ≤ u) :
    0 < 28 * ((δ + 3) * (δ + 4) * (δ + 5) * (δ + 6)) * G δ 1 (δ + 29 / 10 + u) -
        7 * ((δ + 5) * (δ + 6)) * G δ 2 (δ + 29 / 10 + u) +
        2 * G δ 3 (δ + 29 / 10 + u) := by
  have hEq :
      28 * ((δ + 3) * (δ + 4) * (δ + 5) * (δ + 6)) * G δ 1 (δ + 29 / 10 + u) -
        7 * ((δ + 5) * (δ + 6)) * G δ 2 (δ + 29 / 10 + u) +
        2 * G δ 3 (δ + 29 / 10 + u) =
      ((319874031 / 500000 : ℝ) * u ^ 0 + (357069711 / 12500 : ℝ) * u ^ 1 + (10401863 / 1000 : ℝ) * u ^ 2 + (-7566 / 25 : ℝ) * u ^ 3 + (-2167 / 10 : ℝ) * u ^ 4 + (-36 / 5 : ℝ) * u ^ 5 + (2 / 1 : ℝ) * u ^ 6) +
        δ * ((217702659 / 50000 : ℝ) * u ^ 0 + (23875407 / 500 : ℝ) * u ^ 1 + (439333 / 50 : ℝ) * u ^ 2 + (-990 / 1 : ℝ) * u ^ 3 + (-113 / 1 : ℝ) * u ^ 4 + (12 / 1 : ℝ) * u ^ 5) +
        δ ^ 2 * ((56933543 / 10000 : ℝ) * u ^ 0 + (3477881 / 125 : ℝ) * u ^ 1 + (83649 / 50 : ℝ) * u ^ 2 + (-1956 / 5 : ℝ) * u ^ 3 + (23 / 1 : ℝ) * u ^ 4) +
        δ ^ 3 * ((672647 / 250 : ℝ) * u ^ 0 + (171509 / 25 : ℝ) * u ^ 1 + (-318 / 5 : ℝ) * u ^ 2 + (12 / 1 : ℝ) * u ^ 3) +
        δ ^ 4 * ((10924 / 25 : ℝ) * u ^ 0 + (3544 / 5 : ℝ) * u ^ 1 + (16 / 1 : ℝ) * u ^ 2) +
        δ ^ 5 * ((4 / 1 : ℝ) * u ^ 0 + (40 / 1 : ℝ) * u ^ 1) := by
    simp only [G, B, Finset.prod_range_succ, Finset.prod_range_zero]
    push_cast
    ring
  rw [hEq]
  have hp0 := p0_pos u hu
  have hp1 := p1_pos u hu
  have hp2 := p2_pos u hu
  have hp3 := p3_pos u hu
  have hp4 : 0 < (10924 / 25 : ℝ) * u ^ 0 + (3544 / 5 : ℝ) * u ^ 1 + (16 / 1 : ℝ) * u ^ 2 := by positivity
  have hp5 : 0 < (4 / 1 : ℝ) * u ^ 0 + (40 / 1 : ℝ) * u ^ 1 := by positivity
  positivity

private lemma d1_poly_pos (u : ℝ) (hu : 0 ≤ u) :
    0 < 3870 * G 1 1 (37 / 10 + u) - 88 * G 1 2 (37 / 10 + u) + G 1 3 (37 / 10 + u) := by
  have hEq : 3870 * G 1 1 (37 / 10 + u) - 88 * G 1 2 (37 / 10 + u) + G 1 3 (37 / 10 + u) =
      ((145241139 / 1000000 : ℝ) * u ^ 0 + (423848523 / 25000 : ℝ) * u ^ 1 + (6687583 / 2000 : ℝ) * u ^ 2 + (-10731 / 25 : ℝ) * u ^ 3 + (-1923 / 20 : ℝ) * u ^ 4 + (6 / 5 : ℝ) * u ^ 5 + (1 / 1 : ℝ) * u ^ 6) := by
    simp only [G, B, Finset.prod_range_succ, Finset.prod_range_zero]
    push_cast
    ring
  rw [hEq]
  by_cases h1 : u ≤ 8
  · have hB : ((145241139 / 1000000 : ℝ) * u ^ 0 + (423848523 / 25000 : ℝ) * u ^ 1 + (6687583 / 2000 : ℝ) * u ^ 2 + (-10731 / 25 : ℝ) * u ^ 3 + (-1923 / 20 : ℝ) * u ^ 4 + (6 / 5 : ℝ) * u ^ 5 + (1 / 1 : ℝ) * u ^ 6) =
      (145241139 / 262144000000 : ℝ) * u ^ 0 * (8 - u) ^ 6 +
      (68251487097 / 131072000000 : ℝ) * u ^ 1 * (8 - u) ^ 5 +
      (178867781977 / 52428800000 : ℝ) * u ^ 2 * (8 - u) ^ 4 +
      (99772992019 / 13107200000 : ℝ) * u ^ 3 * (8 - u) ^ 3 +
      (317873357337 / 52428800000 : ℝ) * u ^ 4 * (8 - u) ^ 2 +
      (63693933817 / 131072000000 : ℝ) * u ^ 5 * (8 - u) ^ 1 +
      (37643744499 / 262144000000 : ℝ) * u ^ 6 * (8 - u) ^ 0 := by ring
    rw [hB]
    have h0 : 0 ≤ 8 - u := by linarith
    by_cases hz : u = 0
    · subst hz; norm_num
    · have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm hz)
      positivity
  · push Not at h1
    have hT : ((145241139 / 1000000 : ℝ) * u ^ 0 + (423848523 / 25000 : ℝ) * u ^ 1 + (6687583 / 2000 : ℝ) * u ^ 2 + (-10731 / 25 : ℝ) * u ^ 3 + (-1923 / 20 : ℝ) * u ^ 4 + (6 / 5 : ℝ) * u ^ 5 + (1 / 1 : ℝ) * u ^ 6) =
      (37643744499 / 1000000 : ℝ) * (u - 8) ^ 0 +
      (307733123 / 25000 : ℝ) * (u - 8) ^ 1 +
      (47408863 / 2000 : ℝ) * (u - 8) ^ 2 +
      (187549 / 25 : ℝ) * (u - 8) ^ 3 +
      (18237 / 20 : ℝ) * (u - 8) ^ 4 +
      (246 / 5 : ℝ) * (u - 8) ^ 5 +
      (1 / 1 : ℝ) * (u - 8) ^ 6 := by ring
    rw [hT]
    have h0 : 0 ≤ u - 8 := by linarith
    positivity

private lemma parent_identities (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    g x = g (1 - x) ∧ x * g x = 1 + 2 * x ^ 3 + x ^ 4 / (1 - x) := by
  constructor
  · unfold g; ring
  · unfold g
    have hne1 : x ≠ 0 := hx0.ne'
    have hne2 : 1 - x ≠ 0 := (sub_pos.mpr hx1).ne'
    field_simp [hne1, hne2]
    ring

end OMA.P_mo_217567_c2

theorem OMA.solution : type_of% @OMA.S_mo_217567_c2.main := by
  refine ⟨?_, ?_, ?_, OMA.P_mo_217567_c2.parent_identities⟩
  · intro δ Δ c f h
    by_contra hge
    push Not at hge
    set c1 := 28 * ((δ + 3) * (δ + 4) * (δ + 5) * (δ + 6))
    set c2 := -7 * ((δ + 5) * (δ + 6))
    have hs1 := (OMA.P_mo_217567_c2.summable_G h 1).mul_left c1
    have hs2 := (OMA.P_mo_217567_c2.summable_G h 2).mul_left c2
    have hs3 := (OMA.P_mo_217567_c2.summable_G h 3).mul_left (2 : ℝ)
    have hzero : ∑' i, (c1 * (c i * (1 / 2 : ℝ) ^ Δ i * ((Δ i - δ) * OMA.P_mo_217567_c2.G δ 1 (Δ i - δ))) +
        c2 * (c i * (1 / 2 : ℝ) ^ Δ i * ((Δ i - δ) * OMA.P_mo_217567_c2.G δ 2 (Δ i - δ))) +
        2 * (c i * (1 / 2 : ℝ) ^ Δ i * ((Δ i - δ) * OMA.P_mo_217567_c2.G δ 3 (Δ i - δ)))) = 0 := by
      rw [(hs1.add hs2).tsum_add hs3, hs1.tsum_add hs2, tsum_mul_left, tsum_mul_left, tsum_mul_left,
        OMA.P_mo_217567_c2.G_sum_zero h 1, OMA.P_mo_217567_c2.G_sum_zero h 2,
        OMA.P_mo_217567_c2.G_sum_zero h 3]
      ring
    have hterm_pos : ∀ i : ℕ, 0 <
        c1 * (c i * (1 / 2 : ℝ) ^ Δ i * ((Δ i - δ) * OMA.P_mo_217567_c2.G δ 1 (Δ i - δ))) +
        c2 * (c i * (1 / 2 : ℝ) ^ Δ i * ((Δ i - δ) * OMA.P_mo_217567_c2.G δ 2 (Δ i - δ))) +
        2 * (c i * (1 / 2 : ℝ) ^ Δ i * ((Δ i - δ) * OMA.P_mo_217567_c2.G δ 3 (Δ i - δ))) := by
      intro i
      have hΔi : 2 * δ + 29 / 10 ≤ Δ i := hge.trans (h.2.1.monotone (Nat.zero_le i))
      have hu : 0 ≤ Δ i - (2 * δ + 29 / 10) := by linarith
      have hp := OMA.P_mo_217567_c2.univ_poly_pos δ (Δ i - (2 * δ + 29 / 10)) h.1 hu
      have harg : δ + 29 / 10 + (Δ i - (2 * δ + 29 / 10)) = Δ i - δ := by ring
      rw [harg] at hp
      have hfac : 0 < c i * (1 / 2 : ℝ) ^ Δ i * (Δ i - δ) := by
        have hci := h.2.2.2.1 i
        have hpow : 0 < (1 / 2 : ℝ) ^ Δ i := Real.rpow_pos_of_pos (by norm_num) _
        have hsub : 0 < Δ i - δ := by linarith [h.1]
        positivity
      have hrew : c1 * (c i * (1 / 2 : ℝ) ^ Δ i * ((Δ i - δ) * OMA.P_mo_217567_c2.G δ 1 (Δ i - δ))) +
          c2 * (c i * (1 / 2 : ℝ) ^ Δ i * ((Δ i - δ) * OMA.P_mo_217567_c2.G δ 2 (Δ i - δ))) +
          2 * (c i * (1 / 2 : ℝ) ^ Δ i * ((Δ i - δ) * OMA.P_mo_217567_c2.G δ 3 (Δ i - δ))) =
          (c i * (1 / 2 : ℝ) ^ Δ i * (Δ i - δ)) *
            (28 * ((δ + 3) * (δ + 4) * (δ + 5) * (δ + 6)) * OMA.P_mo_217567_c2.G δ 1 (Δ i - δ) -
              7 * ((δ + 5) * (δ + 6)) * OMA.P_mo_217567_c2.G δ 2 (Δ i - δ) +
              2 * OMA.P_mo_217567_c2.G δ 3 (Δ i - δ)) := by
        simp only [c1, c2]; ring
      rw [hrew]
      exact mul_pos hfac hp
    have hpos := ((hs1.add hs2).add hs3).tsum_pos (fun i => (hterm_pos i).le) 0 (hterm_pos 0)
    linarith
  · intro Δ c f h
    by_contra hge
    push Not at hge
    have hs1 := (OMA.P_mo_217567_c2.summable_G h 1).mul_left (3870 : ℝ)
    have hs2 := (OMA.P_mo_217567_c2.summable_G h 2).mul_left (-88 : ℝ)
    have hs3 := OMA.P_mo_217567_c2.summable_G h 3
    have hzero : ∑' i, (3870 * (c i * (1 / 2 : ℝ) ^ Δ i * ((Δ i - 1) * OMA.P_mo_217567_c2.G 1 1 (Δ i - 1))) +
        (-88) * (c i * (1 / 2 : ℝ) ^ Δ i * ((Δ i - 1) * OMA.P_mo_217567_c2.G 1 2 (Δ i - 1))) +
        c i * (1 / 2 : ℝ) ^ Δ i * ((Δ i - 1) * OMA.P_mo_217567_c2.G 1 3 (Δ i - 1))) = 0 := by
      rw [(hs1.add hs2).tsum_add hs3, hs1.tsum_add hs2, tsum_mul_left, tsum_mul_left,
        OMA.P_mo_217567_c2.G_sum_zero h 1, OMA.P_mo_217567_c2.G_sum_zero h 2,
        OMA.P_mo_217567_c2.G_sum_zero h 3]
      ring
    have hterm_pos : ∀ i : ℕ, 0 <
        3870 * (c i * (1 / 2 : ℝ) ^ Δ i * ((Δ i - 1) * OMA.P_mo_217567_c2.G 1 1 (Δ i - 1))) +
        (-88) * (c i * (1 / 2 : ℝ) ^ Δ i * ((Δ i - 1) * OMA.P_mo_217567_c2.G 1 2 (Δ i - 1))) +
        c i * (1 / 2 : ℝ) ^ Δ i * ((Δ i - 1) * OMA.P_mo_217567_c2.G 1 3 (Δ i - 1)) := by
      intro i
      have hΔi : 47 / 10 ≤ Δ i := hge.trans (h.2.1.monotone (Nat.zero_le i))
      have hu : 0 ≤ Δ i - 47 / 10 := by linarith
      have hp := OMA.P_mo_217567_c2.d1_poly_pos (Δ i - 47 / 10) hu
      have harg : 37 / 10 + (Δ i - 47 / 10) = Δ i - 1 := by ring
      rw [harg] at hp
      have hfac : 0 < c i * (1 / 2 : ℝ) ^ Δ i * (Δ i - 1) := by
        have hci := h.2.2.2.1 i
        have hpow : 0 < (1 / 2 : ℝ) ^ Δ i := Real.rpow_pos_of_pos (by norm_num) _
        have hsub : 0 < Δ i - 1 := by linarith
        positivity
      have hrew : 3870 * (c i * (1 / 2 : ℝ) ^ Δ i * ((Δ i - 1) * OMA.P_mo_217567_c2.G 1 1 (Δ i - 1))) +
          (-88) * (c i * (1 / 2 : ℝ) ^ Δ i * ((Δ i - 1) * OMA.P_mo_217567_c2.G 1 2 (Δ i - 1))) +
          c i * (1 / 2 : ℝ) ^ Δ i * ((Δ i - 1) * OMA.P_mo_217567_c2.G 1 3 (Δ i - 1)) =
          (c i * (1 / 2 : ℝ) ^ Δ i * (Δ i - 1)) *
            (3870 * OMA.P_mo_217567_c2.G 1 1 (Δ i - 1) -
              88 * OMA.P_mo_217567_c2.G 1 2 (Δ i - 1) +
              OMA.P_mo_217567_c2.G 1 3 (Δ i - 1)) := by ring
      rw [hrew]
      exact mul_pos hfac hp
    have hpos := ((hs1.add hs2).add hs3).tsum_pos (fun i => (hterm_pos i).le) 0 (hterm_pos 0)
    linarith
  · refine ⟨by norm_num, ?_, ?_, ?_, ?_, fun x hx0 hx1 => (OMA.P_mo_217567_c2.parent_identities x hx0 hx1).1⟩
    · intro i j hij; dsimp; exact_mod_cast Nat.add_lt_add_right hij 3
    · intro i; positivity
    · intro i; dsimp; split_ifs <;> norm_num
    · intro x hx0 hx1
      have hgeom : HasSum (fun n : ℕ => x ^ 4 * x ^ n) (x ^ 4 * (1 - x)⁻¹) :=
        (hasSum_geometric_of_lt_one hx0.le hx1).mul_left (x ^ 4)
      have htail : HasSum (fun i : ℕ => (if i + 1 = 0 then (2 : ℝ) else 1) * x ^ (((i + 1 : ℕ) : ℝ) + 3))
          (x ^ 4 / (1 - x)) := by
        convert hgeom using 1
        · ext i
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, one_mul]
          rw [show ((i + 1 : ℕ) : ℝ) + 3 = ((i + 4 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
          ring
        · rw [div_eq_mul_inv]
      have htail' : HasSum (fun i : ℕ => (if i + 1 = 0 then (2 : ℝ) else 1) * x ^ (((i + 1 : ℕ) : ℝ) + 3))
          ((x * OMA.S_mo_217567_c2.g x - 1) - ∑ i ∈ Finset.range 1, (if i = 0 then (2 : ℝ) else 1) * x ^ ((i : ℝ) + 3)) := by
        have hval_eq : x ^ 4 / (1 - x) =
            (x * OMA.S_mo_217567_c2.g x - 1) - ∑ i ∈ Finset.range 1, (if i = 0 then (2 : ℝ) else 1) * x ^ ((i : ℝ) + 3) := by
          rw [(OMA.P_mo_217567_c2.parent_identities x hx0 hx1).2, Finset.sum_range_one]
          simp only [↓reduceIte, Nat.cast_zero, zero_add]
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          ring
        rw [← hval_eq]
        exact htail
      have hfull := (hasSum_nat_add_iff' 1 (f := fun i : ℕ =>
        (if i = 0 then (2 : ℝ) else 1) * x ^ ((i : ℝ) + 3))).mp htail'
      rw [Real.rpow_one]
      exact hfull
