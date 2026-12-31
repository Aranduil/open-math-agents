import OMAReductions.R_arxiv_2607_27702_R1_H2_R1

/- The Jacobi theta expansion of the MacMahon series (Andrews and Rose), proved from a finite form
of the Jacobi triple product.

Write q = X, V_k = prod_{l=1}^k (1 - q^l), x_m = q^m / (1 - q^m)^2 (the m-th MacMahon variable) and
B_r(i) = binom(i + r, 2 r) + 2 binom(i + r, 2 r + 1), the coefficient of w^r in the polynomial
S_i(w) = z^(-i) + ... + z^i, w = z + 1/z - 2 (`coeff_S`).

Finite identity (`finite_theta`):
  prod_{m=1}^n ((1 - q^m)^2 - w q^m) = sum_{i=0}^n c_n(i + 1) S_i(w),
  c_n(i + 1) = (-1)^i q^(i (i + 1) / 2) V_(2n+1) / (V_(n+i+1) V_(n-i)).
It is proved by induction on n: S_(i+1) = (w + 2) S_i - S_(i-1), the coefficients satisfy a
three-term recursion in n (`c_rec`), and summation by parts telescopes.

Limit. Modulo q^(N+1) and for n = 2N, V_k is the Euler product U for k >= N (pentagonal number
theorem of Mathlib), the elementary symmetric function e_r(x_1, ..., x_n) is the MacMahon series
A_r, and U c_n(i + 1) is (-1)^i q^(i (i + 1) / 2). The product in `finite_theta` is
(-1)^r V_n^2 e_r at w^r (`coeff_theta`), so U^3 A_r = sum_i (-1)^(i+r) B_r(i) q^(i (i + 1) / 2). -/

noncomputable section
open PowerSeries Finset OMA.S_arxiv_2607_27702

theorem var_rel (m : ℕ) (hm : m ≠ 0) : (1 - X ^ m) ^ 2 * macMahonVariable m = X ^ m := by
  have hv : macMahonVariable m = expand m hm (X * (invOneSubPow ℚ 2).val) := by
    ext n
    simp only [macMahonVariable, coeff_mk, coeff_expand]
    cases n / m <;> simp [invOneSubPow_val_succ_eq_mk_add_choose ℚ 1, add_comm]
  have h := (invOneSubPow ℚ 2).inv_val
  rw [invOneSubPow_inv_eq_one_sub_pow] at h
  rw [hv, ← expand_X m hm, ← map_one (expand m hm), ← map_sub, ← map_pow, ← map_mul,
    mul_left_comm, h, mul_one]

/-- The finite Euler product V_k. -/
def v (k : ℕ) : PowerSeries ℚ := ∏ l ∈ range k, (1 - X ^ (l + 1))

theorem v_succ (k : ℕ) : v (k + 1) = v k * (1 - X ^ (k + 1)) := prod_range_succ ..

/-- The inverse finite Euler product with index shifted by one and value 0 at 0. -/
def om : ℕ → PowerSeries ℚ
  | 0 => 0
  | d + 1 => (v d)⁻¹

theorem v_mul_om (k : ℕ) : v k * om (k + 1) = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp [v, map_prod])

theorem om_rel (d : ℕ) : om d = om (d + 1) * (1 - X ^ d) := by
  cases d with
  | zero => simp [om]
  | succ d =>
    change (v d)⁻¹ = (v (d + 1))⁻¹ * _
    rw [v_succ, PowerSeries.mul_inv_rev, mul_right_comm, PowerSeries.inv_mul_cancel _ (by simp),
      one_mul]

/-- The coefficients of the finite theta expansion, shifted by one so that c n 0 = -c n 1. -/
def c (n k : ℕ) : PowerSeries ℚ :=
  (-1) ^ (k + 1) * X ^ k.choose 2 * (v (2 * n + 1) * om (n + k + 1) * om (n + 2 - k))

theorem c_zero {n k : ℕ} (h : n + 2 ≤ k) : c n k = 0 := by
  simp [c, om, Nat.sub_eq_zero_of_le h]

theorem tri_succ (j : ℕ) : (j + 1).choose 2 = j + j.choose 2 := by
  rw [Nat.choose_succ_succ', Nat.choose_one_right]

theorem c_rec (n k : ℕ) : c (n + 1) (k + 1) =
    (1 + X ^ (2 * n + 2)) * c n (k + 1) - X ^ (n + 1) * (c n k + c n (k + 2)) := by
  rcases lt_trichotomy k (n + 1) with h | rfl | h
  · obtain ⟨d, rfl⟩ := Nat.le.dest (Nat.le_of_lt_succ h)
    simp only [c, tri_succ, show 2 * (k + d + 1) + 1 = 2 * (k + d) + 1 + 1 + 1 by ring, v_succ,
      show k + d + 2 - k = d + 2 by omega, show k + d + 2 - (k + 1) = d + 1 by omega, show k + d + 1 + 2 - (k + 1) = d + 2 by omega,
      show k + d + 2 - (k + 2) = d by omega, show k + d + 1 + (k + 1) + 1 = k + d + k + 1 + 1 + 1 by omega,
      show k + d + (k + 1) + 1 = k + d + k + 1 + 1 by omega,
      show k + d + (k + 2) + 1 = k + d + k + 1 + 1 + 1 by omega]
    rw [om_rel d, om_rel (d + 1), om_rel (k + d + k + 1), om_rel (k + d + k + 1 + 1)]
    ring
  · simp (disch := omega) only [c_zero]
    simp only [c, tri_succ (n + 1), show n + 1 + (n + 1 + 1) + 1 = 2 * (n + 1) + 1 + 1 by omega,
      show n + (n + 1) + 1 = 2 * n + 1 + 1 by omega, show n + 1 + 2 - (n + 1 + 1) = 1 by omega,
      show n + 2 - (n + 1) = 1 by omega]
    linear_combination (norm := ring_nf) ((-1) ^ n * X ^ (n + 1 + (n + 1).choose 2) * om 1) *
      (v_mul_om (2 * n + 1) - v_mul_om (2 * (n + 1) + 1))
  · simp (disch := omega) [c_zero]

/-- The kernels S_(k-1) of the expansion, z^(1-k) + ... + z^(k-1), in the variable w. -/
def S : ℕ → PowerSeries (PowerSeries ℚ)
  | 0 => -1
  | 1 => 1
  | k + 2 => X * S (k + 1) + C 2 * S (k + 1) - S k

theorem coeff_S : ∀ i r, coeff r (S (i + 1)) =
    (((i + r).choose (2 * r) + 2 * (i + r).choose (2 * r + 1) : ℕ) : PowerSeries ℚ)
  | 0, r => by cases r <;> simp (disch := omega) [S, Nat.choose_eq_zero_of_lt]
  | 1, r => by
    rcases r with _ | _ | r <;> simp (disch := omega) [S, coeff_X, Nat.choose_eq_zero_of_lt] <;>
      norm_num
  | i + 2, 0 => by
    rw [S, map_sub, map_add, coeff_C_mul, coeff_zero_X_mul, coeff_S (i + 1), coeff_S i]
    simp
    ring
  | i + 2, r + 1 => by
    rw [S, map_sub, map_add, coeff_C_mul, coeff_succ_X_mul, coeff_S (i + 1),
      coeff_S (i + 1), coeff_S i, sub_eq_iff_eq_add]
    norm_cast
    simp +arith only [Nat.choose_succ_succ']

theorem finite_theta (n : ℕ) : ∑ i ∈ range (n + 1), C (c n (i + 1)) * S (i + 1) =
    ∏ m ∈ Icc 1 n, (C ((1 - X ^ m) ^ 2) - C (X ^ m) * X) := by
  induction n with
  | zero =>
    have h : om 1 = 1 := by simp [om, v]
    have h' := v_mul_om 1
    simp [c, S, h, -map_mul, h']
  | succ n ih =>
    have h0 : c n 0 = -c n 1 := by
      simp [c, Nat.choose]
      ring
    have e : ∑ i ∈ range (n + 1), C (c n (i + 1)) * S (i + 1) =
        ∑ i ∈ range (n + 2), C (c n (i + 1)) * S (i + 1) := by
      rw [sum_range_succ _ (n + 1), c_zero le_rfl, map_zero, zero_mul, add_zero]
    have key := sum_range_sub (fun i => C (X ^ (n + 1)) *
      (C (c n i) * S (i + 1) - C (c n (i + 1)) * S i)) (n + 2)
    rw [prod_Icc_succ_top (by omega), ← ih, e, sum_mul, ← sub_eq_zero, ← sum_sub_distrib]
    refine (sum_congr rfl fun i _ => ?_).trans (key.trans ?_)
    · simp only [c_rec, S, map_sub, map_add, map_mul, map_pow, map_one, map_ofNat]
      ring
    · simp (disch := omega) [c_zero, S, h0]

theorem coeff_theta (n r : ℕ) :
    coeff r (∏ m ∈ Icc 1 n, (C ((1 - X ^ m) ^ 2) - C (X ^ m) * X : PowerSeries (PowerSeries ℚ))) =
      v n ^ 2 * ((-1) ^ r * ∑ t ∈ (Icc 1 n).powersetCard r, ∏ m ∈ t, macMahonVariable m) := by
  have e : ∀ m ∈ Icc 1 n, (C ((1 - X ^ m) ^ 2) - C (X ^ m) * X : PowerSeries (PowerSeries ℚ)) =
      C ((1 - X ^ m) ^ 2) * (C (-macMahonVariable m) * X + 1) := fun m hm => by
    rw [mul_add, ← mul_assoc, ← map_mul, mul_neg, var_rel m (by simp at hm; omega), map_neg]
    ring
  have hv : ∏ m ∈ Icc 1 n, (1 - X ^ m : PowerSeries ℚ) = v n := by
    simp [v, ← Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range, add_comm]
  rw [prod_congr rfl e, prod_mul_distrib, ← map_prod, coeff_C_mul, prod_pow, hv, prod_add_one,
    map_sum, powersetCard_eq_filter, sum_filter]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [prod_mul_distrib, prod_const, ← map_prod, coeff_C_mul_X_pow, prod_neg]
  simp only [eq_comm]
  split_ifs <;> simp [*]

theorem OMA.solution : OMA.R_arxiv_2607_27702_R1_H2_R1.H1 := by
  intro r
  ext N
  rw [coeff_mk]
  set U := PowerSeries.map (Int.castRingHom ℚ) (pentagonalSeries ℤ) with hU
  set π := Ideal.Quotient.mk (Ideal.span {(X : PowerSeries ℚ) ^ (N + 1)})
  have hπ (f g : PowerSeries ℚ) : π f = π g ↔ ∀ k ≤ N, coeff k f = coeff k g := by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff]
    simp [sub_eq_zero]
  have hX (k : ℕ) (hk : N < k) : π (X ^ k) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (pow_dvd_pow X hk))
  have hv (n : ℕ) (hn : N ≤ n) : π (v n) = π U := by
    refine (hπ _ _).mpr fun k hk => ?_
    obtain ⟨s, hs, hsn⟩ := ((coeff_prod_one_sub_X_pow_eventually_eq ℤ k).and
      (Filter.eventually_ge_atTop (range n))).exists
    have e : π (v n) = π (∏ i ∈ s, (1 - X ^ (i + 1))) := by
      rw [v, map_prod, map_prod]
      refine prod_subset hsn fun i _ hi => ?_
      rw [map_sub, map_one, hX _ (by simp at hi; omega), sub_zero]
    rw [(hπ _ _).mp e k hk, hU, coeff_map, ← hs, ← coeff_map]
    simp [map_prod]
  have hu (k : ℕ) (hk : N ≤ k) : π U * π (om (k + 1)) = 1 := by
    rw [← hv k hk, ← map_mul, v_mul_om, map_one]
  have hc (i : ℕ) : π (U * c (2 * N) (i + 1)) = π ((-1) ^ i * X ^ (i + 1).choose 2) := by
    obtain hi | hi := le_or_gt i N
    · have h4 := hu (2 * N + i + 1) (by omega)
      have h5 := hu (2 * N - i) (by omega)
      rw [c, show 2 * N + 2 - (i + 1) = 2 * N - i + 1 by omega, ← add_assoc,
        show (-1 : PowerSeries ℚ) ^ (i + 1 + 1) = (-1) ^ i by ring]
      simp only [map_mul, hv (2 * (2 * N) + 1) (by omega)]
      linear_combination π ((-1) ^ i) * π (X ^ (i + 1).choose 2) *
        (π U * π (om (2 * N - i + 1)) * h4 + h5)
    · have : π (X ^ (i + 1).choose 2) = 0 := hX _ (by rw [tri_succ]; omega)
      simp only [c, map_mul, this, mul_zero, zero_mul]
  have hA : π (∑ t ∈ (Icc 1 (2 * N)).powersetCard r, ∏ m ∈ t, macMahonVariable m) =
      π (macMahon r) := by
    refine (hπ _ _).mpr fun j hj => ?_
    rw [macMahon, coeff_mk, map_sum, map_sum]
    refine (sum_subset (powersetCard_mono (Icc_subset_Icc_right (by omega))) fun t ht hj' => ?_).symm
    obtain ⟨i, hi, hij⟩ := not_subset.mp fun h' =>
      hj' (mem_powersetCard.mpr ⟨h', (mem_powersetCard.mp ht).2⟩)
    have := mem_Icc.mp ((mem_powersetCard.mp ht).1 hi)
    refine X_pow_dvd_iff.mp ((X_pow_dvd_iff.mpr fun k hk => ?_).trans (dvd_prod_of_mem _ hi)) j
      (show j < i by simp at hij; omega)
    simp [macMahonVariable, Nat.div_eq_of_lt hk]
  have fin := congrArg (coeff r) (finite_theta (2 * N))
  rw [coeff_theta, map_sum] at fin
  simp only [coeff_C_mul, coeff_S] at fin
  have key : π (U ^ 3 * macMahon r) = π (∑ i ∈ range (2 * N + 1), C ((-1 : ℚ) ^ (i + r) *
      (((i + r).choose (2 * r) + 2 * (i + r).choose (2 * r + 1) : ℕ) : ℚ)) *
        X ^ (i + 1).choose 2) := by
    have e : π (U ^ 3 * macMahon r) = π ((-1) ^ r * (U * ∑ i ∈ range (2 * N + 1), c (2 * N) (i + 1) *
        (((i + r).choose (2 * r) + 2 * (i + r).choose (2 * r + 1) : ℕ) : PowerSeries ℚ))) := by
      have : π (-1) ^ r * π (-1) ^ r = 1 := by rw [← mul_pow, ← map_mul]; simp
      rw [fin]
      simp only [map_mul, map_pow, hv (2 * N) (by omega), hA]
      linear_combination -(π U ^ 3 * π (macMahon r)) * this
    rw [e, mul_sum, mul_sum, map_sum, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_assoc U, map_mul, map_mul _ (U * c _ _), hc, ← map_mul, ← map_mul]
    congr 1
    simp [pow_add, map_ofNat]
    ring
  rw [(hπ _ _).mp key N le_rfl, map_sum,
    sum_subset (range_subset_range.mpr (show N + 1 ≤ 2 * N + 1 by omega))]
  · refine sum_congr rfl fun i _ => ?_
    rw [coeff_C_mul_X_pow, Nat.choose_two_right]
    simp [mul_comm, eq_comm]
  · intro i _ hi
    simp at hi
    have : i ≤ i * (i + 1) / 2 := (Nat.le_div_iff_mul_le two_pos).mpr (by nlinarith)
    exact if_neg (by omega)

end
