import OMAStatements.S_mo_373431
import Mathlib

namespace OMA.S_mo_373431.Helper

open Complex ComplexConjugate Filter Finset Topology

private noncomputable def radius (t : ℝ) : ℝ := Complex.normSq (critZero t)

private lemma radius_eq (t : ℝ) : radius t = 1 / 4 + t ^ 2 := by
  simp [radius, critZero, Complex.normSq_mk]
  ring

private lemma radius_pos (t : ℝ) : 0 < radius t := by
  rw [radius_eq]
  positivity

private lemma radius_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    radius s ≤ radius t := by
  rw [radius_eq, radius_eq]
  gcongr

private lemma radius_lt {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    radius s < radius t := by
  rw [radius_eq, radius_eq]
  gcongr

private lemma crit_ne (t : ℝ) : critZero t ≠ 0 := Complex.normSq_pos.1 (radius_pos t)

private lemma one_sub_crit (t : ℝ) : 1 - critZero t = conj (critZero t) := by
  apply Complex.ext <;> norm_num [critZero]

private lemma lehmer_crit (r : ℕ) (t : ℝ) :
    lehmerTerm r (critZero t) = ((2 * ((critZero t)⁻¹ ^ r).re : ℝ) : ℂ) := by
  rw [lehmerTerm, one_sub_crit, ← map_inv₀, ← map_pow, Complex.add_conj]

private noncomputable def g (r : ℕ) (t : ℝ) : ℝ := (lehmerTerm r (critZero t)).re

private lemma g_eq (r : ℕ) (t : ℝ) : g r t = 2 * ((critZero t)⁻¹ ^ r).re :=
  congrArg Complex.re (lehmer_crit r t)

private lemma power_coords (r : ℕ) (t : ℝ) :
    Complex.normSq ((critZero t)⁻¹ ^ r) * radius t ^ r = 1 := by
  simp [radius, crit_ne]

private lemma g_upper (r : ℕ) (t : ℝ) : g r t ^ 2 * radius t ^ r ≤ 4 := by
  rw [g_eq]
  have h := power_coords r t
  rw [Complex.normSq_apply] at h
  nlinarith only [h, mul_nonneg (sq_nonneg ((critZero t)⁻¹ ^ r).im)
    (pow_nonneg (radius_pos t).le r)]

private lemma g_lower (r : ℕ) (t : ℝ) :
    2 * t ^ 2 / radius t ≤
      g r t ^ 2 * radius t ^ r + g (r + 1) t ^ 2 * radius t ^ (r + 1) := by
  have h := power_coords (r + 1) t
  rw [g_eq, g_eq, show (critZero t)⁻¹ ^ r = (critZero t)⁻¹ ^ (r + 1) * critZero t by
    rw [pow_succ, inv_mul_cancel_right₀ (crit_ne t)], div_le_iff₀ (radius_pos t)]
  generalize (critZero t)⁻¹ ^ (r + 1) = w at h ⊢
  rw [Complex.normSq_apply, pow_succ (radius t)] at h
  rw [Complex.mul_re, pow_succ (radius t)]
  have hP := (mul_pos (pow_pos (radius_pos t) r) (radius_pos t)).le
  have he := radius_eq t
  generalize radius t ^ r = P at *
  rw [he] at *
  simp only [critZero]
  nlinarith only [congrArg (fun x => 2 * t ^ 2 * x) h, mul_nonneg hP (sq_nonneg (w.re - w.im * t)),
    mul_nonneg hP (sq_nonneg (w.re * t))]

lemma part1 (t : ℝ) (r : ℕ) :
    (lehmerTerm r (critZero t)).im = 0 ∧
    g r t ^ 2 ≤ 4 / radius t ^ r ∧
    g r t ^ 2 * radius t ^ r + g (r + 1) t ^ 2 * radius t ^ (r + 1) ≥
      2 * t ^ 2 / radius t :=
  ⟨by rw [lehmer_crit, Complex.ofReal_im],
    (le_div_iff₀ (pow_pos (radius_pos t) r)).2 (g_upper r t), g_lower r t⟩

private lemma sumC_eq (k : ℕ) (f : ℕ → ℂ) : sumC k f = ∑ j ∈ range k, f j := by
  induction k <;> simp [sumC, sum_range_succ, *]

private lemma sumR_eq (k : ℕ) (f : ℕ → ℝ) : sumR k f = ∑ j ∈ range k, f j := by
  induction k <;> simp [sumR, sum_range_succ, *]

private lemma term_abs_le (t T : ℝ) (r : ℕ) (hr : 2 ≤ r) (hT : 0 < T)
    (htr : T ≤ radius t) :
    |g r t| ≤ (radius t)⁻¹ * (4 / T ^ (r / 2 - 1)) := by
  have hR := radius_pos t
  have h4 : 1 ≤ 4 * radius t ^ (r % 2) := by
    have : 1 / 4 ≤ radius t := by
      rw [radius_eq]
      linarith [sq_nonneg t]
    rcases Nat.mod_two_eq_zero_or_one r with h | h <;> norm_num [h] <;> linarith
  have he := mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ hT.le htr (2 * (r / 2 - 1))) h4
    zero_le_one (pow_nonneg hR.le _)) (sq_nonneg (radius t))
  have hr' : radius t ^ r =
      radius t ^ 2 * radius t ^ (2 * (r / 2 - 1)) * radius t ^ (r % 2) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  refine abs_le_of_sq_le_sq ((part1 t r).2.1.trans ?_) (by positivity)
  rw [inv_mul_eq_div, div_div, div_pow, div_le_div_iff₀ (pow_pos hR r) (by positivity), hr']
  linear_combination 4 * he

lemma part2a (M : ℕ) (ts : ℕ → ℝ) (T C : ℝ) (hT : 0 < T)
    (hge : ∀ j, j < M → T ≤ radius (ts j))
    (hsum : sumR M (fun j => (radius (ts j))⁻¹) ≤ C)
    (r : ℕ) (hr : 2 ≤ r) :
    |(sumC M (fun j => lehmerTerm r (critZero (ts j)))).re| ≤ 4 * C / T ^ (r / 2 - 1) := by
  rw [sumR_eq] at hsum
  rw [sumC_eq, re_sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j hj =>
    term_abs_le (ts j) T r hr hT (hge j (mem_range.1 hj))).trans ?_)
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right hsum (by positivity)).trans_eq (by ring)

private lemma tail_sq (j : ℕ) (hj : 2 ≤ j) (T C D : ℝ) (hT : 0 < T)
    (h : |D| ≤ 4 * C / T ^ (j / 2 - 1)) :
    D ^ 2 ≤ (16 * C ^ 2 * (T ^ 2 + T ^ 3)) / T ^ j := by
  have hpow : T ^ j = (T ^ (j / 2 - 1)) ^ 2 * T ^ (2 + j % 2) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hbound : T ^ (2 + j % 2) ≤ T ^ 2 + T ^ 3 := by
    rcases Nat.mod_two_eq_zero_or_one j with h | h <;> norm_num [h] <;> positivity
  refine (sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2).trans ?_
  rw [hpow, mul_div_mul_comm, div_pow, mul_pow, show (4 : ℝ) ^ 2 = 16 by norm_num]
  exact le_mul_of_one_le_right (by positivity) ((one_le_div (by positivity)).2 hbound)

private lemma scaled_bound (j : ℕ) (W V T X q a b : ℝ)
    (hW : 0 < W) (hV : 0 < V) (hT : 0 < T) (hX : 0 ≤ X)
    (hWT : W / T ≤ q) (hWV : W / V ≤ q)
    (hd : (a - b) ^ 2 ≤ X / T ^ j) (hb : b ^ 2 * V ^ j ≤ 4) :
    a ^ 2 * W ^ j ≤ (2 * X + 8) * q ^ j := by
  have ha : a ^ 2 ≤ 2 * (X / T ^ j) + 2 * (4 / V ^ j) := by
    nlinarith only [sq_nonneg (a - 2 * b), hd, (le_div_iff₀ (pow_pos hV j)).2 hb]
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hW.le hT.le) hWT j) hX
  have h2 := pow_le_pow_left₀ (div_nonneg hW.le hV.le) hWV j
  rw [div_pow] at h1 h2
  refine (mul_le_mul_of_nonneg_right ha (pow_nonneg hW.le j)).trans ?_
  linear_combination 2 * h1 + 8 * h2

lemma part2b (N : ℕ) (ρ : ℕ → ℂ) (t T C y0 e : ℝ)
    (ht : 0 < t) (hρ : ρ N = critZero t) (hT : radius t < T)
    (_ : 0 ≤ C) (hy0 : 0 < y0) (he : 0 < e) :
    ∃ rStar : ℕ, ∀ (r : ℕ) (σ : ℕ → ℂ),
      rStar ≤ r →
      |(σ r - lehmerPartial r (N + 1) ρ).re| ≤ 4 * C / T ^ (r / 2 - 1) →
      |(σ (r + 1) - lehmerPartial (r + 1) (N + 1) ρ).re| ≤ 4 * C / T ^ ((r + 1) / 2 - 1) →
      ∀ y : ℝ, y0 ≤ y →
        recoveryResidual r N σ ρ (critZero y) = 0 →
        recoveryResidual (r + 1) N σ ρ (critZero y) = 0 →
        |y - t| < e := by
  let R := radius t
  let U := radius (t + e)
  let L := radius (max (t - e) 0)
  have hR : 0 < R := radius_pos t
  have hT0 : 0 < T := hR.trans hT
  let q := max (R / T) (max (R / U) (L / R))
  obtain ⟨hqT, hqU, hqL⟩ : R / T ≤ q ∧ R / U ≤ q ∧ L / R ≤ q := by simp [q]
  have hq1 : q < 1 := max_lt ((div_lt_one hT0).2 hT)
    (max_lt ((div_lt_one (radius_pos _)).2 (radius_lt ht.le (lt_add_of_pos_right t he)))
      ((div_lt_one hR).2 (radius_lt (le_max_right _ _) (max_lt (sub_lt_self t he) ht))))
  have hq0 : 0 ≤ q := (div_nonneg hR.le hT0.le).trans hqT
  let X := 16 * C ^ 2 * (T ^ 2 + T ^ 3)
  have hX : 0 ≤ X := by dsimp [X]; positivity
  let δ := min (2 * t ^ 2 / R) (2 * y0 ^ 2 / R)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨r0, hr0⟩ := eventually_atTop.1
    (((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (2 * X + 8)).eventually_lt_const
      (u := δ / 2) (by linarith))
  refine ⟨max r0 2, fun r σ hr hd hd' y hy hy1 hy2 => ?_⟩
  have hr2 : 2 ≤ r := le_of_max_le_right hr
  have e1 := hr0 r (le_of_max_le_left hr)
  have e2 := hr0 (r + 1) (by omega)
  have diff (j : ℕ) (hj : recoveryResidual j N σ ρ (critZero y) = 0) :
      (σ j - lehmerPartial j (N + 1) ρ).re = g j y - g j t := by
    rw [sub_eq_zero.1 hj, show lehmerPartial j (N + 1) ρ =
        lehmerPartial j N ρ + lehmerTerm j (ρ N) from rfl, hρ, add_sub_add_left_eq_sub, sub_re]
    rfl
  rw [diff r hy1] at hd
  rw [diff (r + 1) hy2] at hd'
  have d1 := tail_sq r hr2 T C _ hT0 hd
  have d2 := tail_sq (r + 1) (by omega) T C _ hT0 hd'
  have key (a b : ℝ) (haT : radius a / T ≤ q) (hab : radius a / radius b ≤ q)
      (ha : δ ≤ 2 * a ^ 2 / radius a) (h1 : (g r a - g r b) ^ 2 ≤ X / T ^ r)
      (h2 : (g (r + 1) a - g (r + 1) b) ^ 2 ≤ X / T ^ (r + 1)) : False := by
    have a1 := scaled_bound r _ _ T X q _ _ (radius_pos a) (radius_pos b) hT0 hX haT hab h1
      (g_upper r b)
    have a2 := scaled_bound (r + 1) _ _ T X q _ _ (radius_pos a) (radius_pos b) hT0 hX haT hab h2
      (g_upper (r + 1) b)
    linarith only [a1, a2, g_lower r a, ha, e1, e2]
  by_contra h
  rcases (le_abs.1 (le_of_not_gt h)).symm with hlo | hhi
  · have hyL : radius y ≤ L := radius_mono (hy0.le.trans hy) (le_max_of_le_left (by linarith))
    have hyR : radius y ≤ R := radius_mono (hy0.le.trans hy) (by linarith)
    exact key y t ((div_le_div_of_nonneg_right hyR hT0.le).trans hqT)
      ((div_le_div_of_nonneg_right hyL hR.le).trans hqL)
      ((min_le_right _ _).trans (div_le_div₀ (by positivity) (by gcongr) (radius_pos y) hyR)) d1 d2
  · have hyU : U ≤ radius y := radius_mono (by linarith) (by linarith)
    exact key t y hqT ((div_le_div_of_nonneg_left hR.le (radius_pos _) hyU).trans hqU)
      (min_le_left _ _) ((sub_sq_comm _ _).trans_le d1) ((sub_sq_comm _ _).trans_le d2)

lemma part3 (r : ℕ) (t : ℝ) (_ : 1 ≤ r) (_ : 0 < t) :
    ∃ u : ℝ, t < u ∧ (2 : ℝ) / 3 < (radius t / radius u) ^ r := by
  have hc : ContinuousAt (fun u => (radius t / radius u) ^ r) t := by
    simp only [radius_eq]
    fun_prop (disch := positivity)
  have h : ∀ᶠ u in 𝓝[>] t, (2 : ℝ) / 3 < (radius t / radius u) ^ r :=
    hc.continuousWithinAt.eventually_const_lt
      (by norm_num [(radius_pos t).ne'])
  obtain ⟨u, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨u, h2, h1⟩

private lemma mulLinearFactor_sum (a : ℂ) (c : ℕ → ℂ) (m : ℕ) : ∀ f : ℕ → ℂ,
    ∑ j ∈ range (m + 1), f j * mulLinearFactor a c (m - j) =
      ∑ j ∈ range (m + 1), f j * c (m - j) - a * ∑ j ∈ range m, f j * c (m - 1 - j) := by
  induction m with
  | zero => simp [mulLinearFactor]
  | succ m ih =>
    intro f
    rw [sum_range_succ' _ m, sum_range_succ' _ (m + 1), sum_range_succ' _ (m + 1)]
    simp only [Nat.add_sub_add_right, Nat.add_sub_cancel, Nat.sub_zero]
    rw [ih fun j => f (j + 1), mulLinearFactor]
    simp only [Nat.sub_sub, add_comm]
    ring

private lemma mulLinearFactor_recurrence (a : ℂ) (c S : ℕ → ℂ)
    (hc : ∀ n : ℕ, (n : ℂ) * c n + ∑ j ∈ range n, S (j + 1) * c (n - 1 - j) = 0) :
    ∀ n : ℕ, (n : ℂ) * mulLinearFactor a c n +
      ∑ j ∈ range n, (S (j + 1) + a ^ (j + 1)) * mulLinearFactor a c (n - 1 - j) = 0 := by
  rintro (_ | m)
  · simp
  have h1 := hc (m + 1)
  have h0 := hc m
  have h2 : ∑ j ∈ range (m + 1), a ^ (j + 1) * c (m - j) =
      a * c m + a * ∑ j ∈ range m, a ^ (j + 1) * c (m - 1 - j) := by
    simp [sum_range_succ', mul_sum, pow_succ', mul_assoc, Nat.sub_sub, add_comm]
  simp only [Nat.add_sub_cancel, add_mul, sum_add_distrib, mulLinearFactor_sum] at h1 ⊢
  rw [h2, mulLinearFactor]
  push_cast at h1 ⊢
  linear_combination h1 - a * h0

lemma part4 (m : ℕ) (ρ : ℕ → ℂ) (n : ℕ) :
    (n : ℂ) * pairProdCoeff m ρ n +
      sumC n (fun j => lehmerPartial (j + 1) m ρ * pairProdCoeff m ρ (n - 1 - j)) = 0 := by
  rw [sumC_eq]
  induction m generalizing n with
  | zero => cases n <;> simp [pairProdCoeff, lehmerPartial, sumC]
  | succ m ih =>
    have h (r : ℕ) : lehmerPartial r (m + 1) ρ =
        lehmerPartial r m ρ + (ρ m)⁻¹ ^ r + (1 - ρ m)⁻¹ ^ r := (add_assoc _ _ _).symm
    simp only [h]
    exact mulLinearFactor_recurrence (1 - ρ m)⁻¹ _ (fun r => lehmerPartial r m ρ + (ρ m)⁻¹ ^ r)
      (mulLinearFactor_recurrence (ρ m)⁻¹ _ (fun r => lehmerPartial r m ρ) ih) n

lemma part5a (z : ℂ) (hz : z ≠ 0) :
    Complex.normSq (1 - z⁻¹) = 1 ↔ z.re = 1 / 2 := by
  rw [show 1 - z⁻¹ = (z - 1) / z by field_simp, map_div₀,
    div_eq_one_iff_eq (Complex.normSq_pos.2 hz).ne']
  simp [Complex.normSq_apply]
  constructor <;> intro <;> linarith

private lemma keiper_crit (t : ℝ) (n : ℕ) :
    keiperLiTerm n (critZero t) = ((2 - 2 * ((1 - (critZero t)⁻¹) ^ n).re : ℝ) : ℂ) := by
  have h : 1 - (1 - critZero t)⁻¹ = conj (1 - (critZero t)⁻¹) := by
    rw [one_sub_crit, map_sub, map_one, map_inv₀]
  rw [keiperLiTerm, h, ← map_pow]
  push_cast [re_eq_add_conj]
  ring

private lemma unit_crit (t : ℝ) : ‖1 - (critZero t)⁻¹‖ = 1 := by
  rw [norm_def, (part5a _ (crit_ne t)).2 rfl, Real.sqrt_one]

lemma part5b (t : ℝ) (n : ℕ) :
    (keiperLiTerm n (critZero t)).im = 0 ∧
    0 ≤ (keiperLiTerm n (critZero t)).re ∧
    (keiperLiTerm n (critZero t)).re ≤ 4 := by
  rw [keiper_crit, Complex.ofReal_im, Complex.ofReal_re]
  have h := abs_le.1 ((abs_re_le_norm ((1 - (critZero t)⁻¹) ^ n)).trans_eq
    (by rw [norm_pow, unit_crit, one_pow]))
  exact ⟨rfl, by linarith only [h.2], by linarith only [h.1]⟩

private lemma power_re_nonpos (z : ℂ) (hz : ‖z‖ = 1) (hi : 0 < z.im) :
    ∃ n : ℕ, 1 ≤ n ∧ (z ^ n).re ≤ 0 := by
  have ha : 0 < z.arg := (arg_nonneg_iff.2 hi.le).lt_of_ne fun h =>
    hi.ne' (arg_eq_zero_iff.1 h.symm).2
  have hpi := arg_le_pi z
  have hz' : z = exp (z.arg * I) := by simpa [hz] using (norm_mul_exp_arg_mul_I z).symm
  generalize z.arg = θ at ha hpi hz'
  subst z
  refine ⟨⌈Real.pi / 2 / θ⌉₊, Nat.ceil_pos.2 (by positivity), ?_⟩
  rw [← exp_nat_mul, ← mul_assoc, ← ofReal_natCast, ← ofReal_mul, exp_ofReal_mul_I_re]
  have := mul_lt_mul_of_pos_right
    (Nat.ceil_lt_add_one (show 0 ≤ Real.pi / 2 / θ by positivity)) ha
  rw [add_mul, div_mul_cancel₀ _ ha.ne'] at this
  exact Real.cos_nonpos_of_pi_div_two_le_of_le ((div_le_iff₀ ha).1 (Nat.le_ceil _)) (by linarith)

lemma part5c (t : ℝ) (ht : 0 < t) :
    ∃ n : ℕ, 1 ≤ n ∧ 2 ≤ (keiperLiTerm n (critZero t)).re := by
  have hi : 0 < (1 - (critZero t)⁻¹).im := by
    rw [sub_im, one_im, inv_im, zero_sub, neg_div, neg_neg]
    exact div_pos ht (radius_pos t)
  obtain ⟨n, hn, hp⟩ := power_re_nonpos _ (unit_crit t) hi
  refine ⟨n, hn, ?_⟩
  rw [keiper_crit, Complex.ofReal_re]
  linarith only [hp]

end OMA.S_mo_373431.Helper

open OMA.S_mo_373431.Helper in
theorem OMA.solution : type_of% @OMA.S_mo_373431.main :=
  ⟨part1, part2a, part2b, part3, fun m ρ n _ => part4 m ρ n, ⟨part5a, part5b, part5c⟩⟩
