import OMAReductions.R_oeis_a359945_R3
/- Adapted from Siddhartha Mahajan, suranyi-lean (4bed305b), Apache-2.0.
   https://github.com/Siddhartha-Mahajan/suranyi-lean
   Modified for Mathlib on Lean 4.33.1 and the A359945 statement. -/
namespace ChebyshevBound

open Real Chebyshev ArithmeticFunction

private lemma log6_eq : Real.log 6 = Real.log 2 + Real.log 3 := by
  rw [← Real.log_mul (by norm_num) (by norm_num)]
  norm_num

private lemma log30_eq : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
  rw [← log6_eq, ← Real.log_mul (by norm_num) (by norm_num)]
  norm_num

noncomputable def T (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, Real.log k

lemma T_succ (n : ℕ) : T (n + 1) = T n + Real.log (n + 1) := by
  simp only [T, Finset.sum_Icc_succ_top (Nat.succ_pos n)]
  push_cast; rfl

lemma T_bound_lo : ∀ (n : ℕ), (n : ℝ) * Real.log n - n ≤ T n
  | 0 => by simp [T]
  | 1 => by simp [T]
  | n + 2 => by
    have ih := T_bound_lo (n + 1)
    rw [T_succ]
    set m : ℝ := ((n + 1 : ℕ) : ℝ)
    have hm_pos : (0 : ℝ) < m := by dsimp [m]; positivity
    have hlog : Real.log (m + 1) - Real.log m ≤ 1 / m := by
      rw [← Real.log_div (by positivity) hm_pos.ne', show (m + 1) / m = 1 + 1 / m by field_simp]
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / m by positivity)]
    have hmul : m * (Real.log (m + 1) - Real.log m) ≤ 1 := by
      calc m * (Real.log (m + 1) - Real.log m) ≤ m * (1 / m) := by gcongr
        _ = 1 := mul_one_div_cancel hm_pos.ne'
    have hm1 : ((n + 2 : ℕ) : ℝ) = m + 1 := by dsimp [m]; push_cast; ring
    have hm_eq : ((n + 1 : ℕ) : ℝ) = m := rfl
    rw [hm1]
    have halg : (m + 1) * Real.log (m + 1) - (m + 1) =
        (m * Real.log m - m) + m * (Real.log (m + 1) - Real.log m) + Real.log (m + 1) - 1 := by ring
    linarith

lemma T_bound_hi : ∀ (n : ℕ), 1 ≤ n → T n ≤ (n : ℝ) * Real.log n - n + Real.log n + 1
  | 0, hn => by omega
  | 1, _ => by simp [T]
  | n + 2, _ => by
    have ih := T_bound_hi (n + 1) (by omega)
    rw [T_succ]
    set m : ℝ := ((n + 1 : ℕ) : ℝ)
    have hm_pos : (0 : ℝ) < m := by dsimp [m]; positivity
    have hlog : 1 / (m + 1) ≤ Real.log (m + 1) - Real.log m := by
      have h1 : Real.log (m / (m + 1)) ≤ m / (m + 1) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div hm_pos.ne' (by positivity)] at h1
      have h2 : m / (m + 1) - 1 = -(1 / (m + 1)) := by field_simp; ring
      linarith
    have hmul : 1 ≤ (m + 1) * (Real.log (m + 1) - Real.log m) := by
      calc 1 = (m + 1) * (1 / (m + 1)) := (mul_one_div_cancel (by positivity)).symm
        _ ≤ (m + 1) * (Real.log (m + 1) - Real.log m) := by gcongr
    have hm1 : ((n + 2 : ℕ) : ℝ) = m + 1 := by dsimp [m]; push_cast; ring
    have hm_eq : ((n + 1 : ℕ) : ℝ) = m := rfl
    rw [hm1]
    have halg : (m + 1) * Real.log (m + 1) - (m + 1) + Real.log (m + 1) + 1 =
        (m * Real.log m - m + Real.log m + 1) + (m + 1) * (Real.log (m + 1) - Real.log m) +
        Real.log (m + 1) - 1 := by ring
    have hlog_nn : 0 ≤ Real.log (m + 1) - Real.log m := by
      have : 0 < 1 / (m + 1) := by positivity
      linarith
    linarith

lemma T_eq_sum_vonMangoldt (n : ℕ) :
    T n = ∑ d ∈ Finset.Icc 1 n, Λ d * ((n / d : ℕ) : ℝ) := by
  unfold T
  have h1 : ∑ k ∈ Finset.Icc 1 n, Real.log k =
      ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ k.divisors, Λ d := by
    refine Finset.sum_congr rfl fun k _ => (vonMangoldt_sum (n := k)).symm
  rw [h1]
  have h2 : ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ k.divisors, Λ d =
      ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ Finset.Icc 1 n, if d ∣ k then Λ d else 0 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    constructor
    · rintro ⟨hd, hk0⟩
      exact ⟨⟨Nat.pos_of_ne_zero (fun h => by simp [h] at hd; omega),
        (Nat.le_of_dvd (by omega) hd).trans hkn⟩, hd⟩
    · rintro ⟨⟨hd1, _⟩, hd⟩
      exact ⟨hd, by omega⟩
  rw [h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hcard : (Finset.filter (fun k => d ∣ k) (Finset.Icc 1 n)).card = n / d := by
    have : Finset.filter (fun k => d ∣ k) (Finset.Icc 1 n) =
        (Finset.Icc 1 (n / d)).image (fun q => d * q) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hk1, hkn⟩, q, rfl⟩
        exact ⟨q, ⟨by nlinarith, (Nat.le_div_iff_mul_le hd1).mpr (by linarith)⟩, rfl⟩
      · rintro ⟨q, ⟨hq1, hqn⟩, rfl⟩
        exact ⟨⟨by nlinarith, mul_comm d q ▸ (Nat.le_div_iff_mul_le hd1).mp hqn⟩, ⟨q, rfl⟩⟩
    have hinj : Function.Injective (fun q => d * q) :=
      fun a b h => Nat.eq_of_mul_eq_mul_left hd1 h
    rw [this, Finset.card_image_of_injective _ hinj, Nat.card_Icc]
    simp
  rw [hcard]

private lemma cheb_coeff_nonneg (x : ℕ) :
    (0 : ℤ) ≤ (x : ℤ) - (x / 2 : ℕ) - (x / 3 : ℕ) - (x / 5 : ℕ) + (x / 30 : ℕ) := by omega

private lemma cheb_coeff_pos {x : ℕ} (hx1 : 1 ≤ x) (hx5 : x ≤ 5) :
    (1 : ℤ) ≤ (x : ℤ) - (x / 2 : ℕ) - (x / 3 : ℕ) - (x / 5 : ℕ) + (x / 30 : ℕ) := by omega

lemma psi_sub_psi_div6_le (n : ℕ) :
    ψ n - ψ (n / 6 : ℕ) ≤ T n - T (n / 2) - T (n / 3) - T (n / 5) + T (n / 30) := by
  have hsub : ψ n - ψ (n / 6 : ℕ) =
      ∑ d ∈ Finset.Icc (n / 6 + 1) n, Λ d := by
    rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.psi_eq_sum_Icc]
    rw [Nat.floor_natCast n, Nat.floor_natCast (n / 6)]
    have hsplit (m : ℕ) : ∑ d ∈ Finset.Icc 0 m, Λ d = ∑ d ∈ Finset.Icc 1 m, Λ d := by
      have h0 : Finset.Icc 0 m = insert 0 (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h0, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
    rw [hsplit n, hsplit (n / 6)]
    rw [← Finset.Ico_succ_right_eq_Icc, ← Finset.Ico_succ_right_eq_Icc,
      ← Finset.Ico_succ_right_eq_Icc]
    have hle : n / 6 ≤ n := Nat.div_le_self n 6
    have h1 := Finset.sum_Ico_consecutive (fun d => Λ d) (show 1 ≤ Order.succ (n / 6) by
      rw [Order.succ_eq_add_one]; omega)
      (show Order.succ (n / 6) ≤ Order.succ n by rw [Order.succ_eq_add_one, Order.succ_eq_add_one]; omega)
    simp only [Order.succ_eq_add_one] at h1 ⊢
    linarith
  have hT : T n - T (n / 2) - T (n / 3) - T (n / 5) + T (n / 30) =
      ∑ d ∈ Finset.Icc 1 n, Λ d *
        ((((n / d : ℕ) : ℤ) - ((n / 2 / d : ℕ) : ℤ) - ((n / 3 / d : ℕ) : ℤ) -
          ((n / 5 / d : ℕ) : ℤ) + ((n / 30 / d : ℕ) : ℤ) : ℤ) : ℝ) := by
    have hexpand (m : ℕ) (hm : m ≤ n) :
        T m = ∑ d ∈ Finset.Icc 1 n, Λ d * ((m / d : ℕ) : ℝ) := by
      rw [T_eq_sum_vonMangoldt]
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right hm) fun d hd hnd => ?_
      simp only [Finset.mem_Icc, not_and, not_le] at hnd hd
      rw [Nat.div_eq_of_lt (hnd hd.1), Nat.cast_zero, mul_zero]
    rw [hexpand n le_rfl, hexpand (n / 2) (Nat.div_le_self n 2),
      hexpand (n / 3) (Nat.div_le_self n 3), hexpand (n / 5) (Nat.div_le_self n 5),
      hexpand (n / 30) (Nat.div_le_self n 30)]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast]
    ring
  rw [hsub, hT]
  have hdiv_eq (k d : ℕ) : n / k / d = n / d / k := by
    rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
  calc ∑ d ∈ Finset.Icc (n / 6 + 1) n, Λ d
      ≤ ∑ d ∈ Finset.Icc (n / 6 + 1) n, Λ d *
          ((((n / d : ℕ) : ℤ) - ((n / 2 / d : ℕ) : ℤ) - ((n / 3 / d : ℕ) : ℤ) -
            ((n / 5 / d : ℕ) : ℤ) + ((n / 30 / d : ℕ) : ℤ) : ℤ) : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd1 : n / 6 + 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hdn : d ≤ n := (Finset.mem_Icc.mp hd).2
        have hx1 : 1 ≤ n / d := Nat.div_pos hdn (by omega)
        have hx5 : n / d ≤ 5 := by
          by_contra h5
          push Not at h5
          have : 6 * d ≤ n := by nlinarith [Nat.div_mul_le_self n d]
          have : d ≤ n / 6 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
          omega
        rw [hdiv_eq 2 d, hdiv_eq 3 d, hdiv_eq 5 d, hdiv_eq 30 d]
        have hcr : (1 : ℝ) ≤ ((((n / d : ℕ) : ℤ) - ((n / d / 2 : ℕ) : ℤ) -
            ((n / d / 3 : ℕ) : ℤ) - ((n / d / 5 : ℕ) : ℤ) + ((n / d / 30 : ℕ) : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast cheb_coeff_pos hx1 hx5
        exact le_mul_of_one_le_right vonMangoldt_nonneg hcr
    _ ≤ ∑ d ∈ Finset.Icc 1 n, Λ d *
          ((((n / d : ℕ) : ℤ) - ((n / 2 / d : ℕ) : ℤ) - ((n / 3 / d : ℕ) : ℤ) -
            ((n / 5 / d : ℕ) : ℤ) + ((n / 30 / d : ℕ) : ℤ) : ℤ) : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by omega)) ?_
        intro d _ _
        rw [hdiv_eq 2 d, hdiv_eq 3 d, hdiv_eq 5 d, hdiv_eq 30 d]
        have hc : (0 : ℝ) ≤ ((((n / d : ℕ) : ℤ) - ((n / d / 2 : ℕ) : ℤ) -
            ((n / d / 3 : ℕ) : ℤ) - ((n / d / 5 : ℕ) : ℤ) + ((n / d / 30 : ℕ) : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast cheb_coeff_nonneg (n / d)
        exact mul_nonneg vonMangoldt_nonneg hc

private lemma T_div_lo (n k : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) :
    ((n : ℝ) / k) * Real.log ((n : ℝ) / k) - (n : ℝ) / k - Real.log n - 1 ≤ T (n / k) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hnk_pos : (0 : ℝ) < (n : ℝ) / k := div_pos hn_pos hk_pos
  have hm_ge1 : 1 ≤ n / k := Nat.div_pos hn hk
  have hm_le : ((n / k : ℕ) : ℝ) ≤ (n : ℝ) / k := Nat.cast_div_le
  have hm_gt : (n : ℝ) / k - 1 < ((n / k : ℕ) : ℝ) := by
    have : n < k * (n / k + 1) := by linarith [Nat.lt_div_mul_add hk (a := n)]
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hk_pos]
    exact_mod_cast (by linarith : n < (n / k + 1) * k)
  have hm_pos : (0 : ℝ) < ((n / k : ℕ) : ℝ) := by exact_mod_cast hm_ge1
  have hlog : ((n / k : ℕ) : ℝ) * (Real.log ((n : ℝ) / k) - Real.log ((n / k : ℕ) : ℝ)) ≤ 1 := by
    rw [← Real.log_div hnk_pos.ne' hm_pos.ne']
    have h1 : Real.log (((n : ℝ) / k) / ((n / k : ℕ) : ℝ)) ≤ ((n : ℝ) / k) / ((n / k : ℕ) : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hnk_pos hm_pos)
    calc ((n / k : ℕ) : ℝ) * Real.log (((n : ℝ) / k) / ((n / k : ℕ) : ℝ))
        ≤ ((n / k : ℕ) : ℝ) * (((n : ℝ) / k) / ((n / k : ℕ) : ℝ) - 1) := by gcongr
      _ = (n : ℝ) / k - ((n / k : ℕ) : ℝ) := by field_simp
      _ ≤ 1 := by linarith
  have hlog_nk_nn : 0 ≤ Real.log ((n : ℝ) / k) := by
    apply Real.log_nonneg
    rw [one_le_div hk_pos]
    exact_mod_cast hn
  have hlog_le : Real.log ((n : ℝ) / k) ≤ Real.log n := by
    apply Real.log_le_log hnk_pos
    exact div_le_self hn_pos.le (by exact_mod_cast hk)
  have hprod : ((n : ℝ) / k) * Real.log ((n : ℝ) / k) - Real.log n ≤
      ((n / k : ℕ) : ℝ) * Real.log ((n : ℝ) / k) := by
    have h1 : ((n : ℝ) / k - ((n / k : ℕ) : ℝ)) * Real.log ((n : ℝ) / k) ≤ 1 * Real.log n :=
      mul_le_mul (by linarith) hlog_le hlog_nk_nn (by norm_num)
    linarith
  linarith [T_bound_lo (n / k)]

private lemma T_div_hi (n : ℕ) (hn : 1 ≤ n) :
    T (n / 30) ≤ ((n : ℝ) / 30) * Real.log ((n : ℝ) / 30) - (n : ℝ) / 30 + Real.log n + 5 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases h30 : n < 30
  · rw [Nat.div_eq_of_lt h30]
    simp only [T, Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.sum_empty]
    have hlog30 : Real.log 30 ≤ 3.5 := by linarith only [log6_eq, log30_eq, Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]
    have hlog_ge : -Real.log 30 ≤ Real.log ((n : ℝ) / 30) := by
      rw [Real.log_div hn_pos.ne' (by norm_num)]
      linarith [Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)]
    have h1 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    have h2 : (n : ℝ) / 30 ≤ 1 := by
      rw [div_le_one (by norm_num)]; exact_mod_cast h30.le
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) / 30 by positivity]
  · push Not at h30
    have hm_ge1 : 1 ≤ n / 30 := Nat.div_pos h30 (by norm_num)
    have hhi := T_bound_hi (n / 30) hm_ge1
    have hm_le : ((n / 30 : ℕ) : ℝ) ≤ (n : ℝ) / 30 := Nat.cast_div_le
    have hm_pos : (0 : ℝ) < ((n / 30 : ℕ) : ℝ) := by exact_mod_cast hm_ge1
    have hlog_m : Real.log ((n / 30 : ℕ) : ℝ) ≤ Real.log ((n : ℝ) / 30) :=
      Real.log_le_log hm_pos hm_le
    have hlog_n : Real.log ((n : ℝ) / 30) ≤ Real.log n :=
      Real.log_le_log (by positivity) (div_le_self hn_pos.le (by norm_num))
    have hlog_m_n : Real.log ((n / 30 : ℕ) : ℝ) ≤ Real.log n := hlog_m.trans hlog_n
    have h0 : 0 ≤ Real.log ((n : ℝ) / 30) := by
      apply Real.log_nonneg; rw [one_le_div (by norm_num)]; exact_mod_cast h30
    have h1 : ((n / 30 : ℕ) : ℝ) * Real.log ((n / 30 : ℕ) : ℝ) ≤
        ((n : ℝ) / 30) * Real.log ((n : ℝ) / 30) := by
      calc ((n / 30 : ℕ) : ℝ) * Real.log ((n / 30 : ℕ) : ℝ)
          ≤ ((n / 30 : ℕ) : ℝ) * Real.log ((n : ℝ) / 30) := by gcongr
        _ ≤ ((n : ℝ) / 30) * Real.log ((n : ℝ) / 30) := by gcongr
    have h2 : (n : ℝ) / 30 - 1 < ((n / 30 : ℕ) : ℝ) := by
      have : n < 30 * (n / 30 + 1) := by linarith [Nat.lt_div_mul_add (by norm_num : 0 < 30) (a := n)]
      rw [sub_lt_iff_lt_add, div_lt_iff₀ (by norm_num)]
      exact_mod_cast (by linarith : n < (n / 30 + 1) * 30)
    linarith

lemma psi_le_chebyshev : ∀ (n : ℕ), 1 ≤ n →
    ψ n ≤ 1.1056 * (n : ℝ) + 2 * (Real.log n) ^ 2 + 10 * Real.log n + 35 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h N ih_all =>
    intro hN1
    by_cases hN5 : N < 6
    · have hpsi : ψ (N : ℕ) ≤ 5 * Real.log 5 := by
        calc ψ (N : ℕ) ≤ ψ 5 := Chebyshev.psi_mono (by exact_mod_cast (by omega : N ≤ 5))
          _ ≤ (Nat.primeCounting 5 : ℝ) * Real.log 5 := Chebyshev.psi_le_primeCounting_mul_log 5
          _ ≤ 5 * Real.log 5 := by
              gcongr
              exact_mod_cast (by decide : Nat.primeCounting 5 ≤ 5)
      have hlog5 : Real.log 5 ≤ 2 := by linarith only [log6_eq, log30_eq, Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]
      have hsq_nn : 0 ≤ (Real.log (N : ℝ)) ^ 2 := sq_nonneg _
      have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
      have hn_nn : (0 : ℝ) ≤ (N : ℝ) := by positivity
      linarith
    · push Not at hN5
      have hN6 : 6 ≤ N := hN5
      have hdiv6_ge1 : 1 ≤ N / 6 := Nat.div_pos hN6 (by norm_num)
      have hdiv6_lt : N / 6 < N := Nat.div_lt_self (by omega) (by norm_num)
      have ih := ih_all (N / 6) hdiv6_lt hdiv6_ge1
      have hsub := psi_sub_psi_div6_le N
      have hTn := T_bound_hi N hN1
      have hT2 := T_div_lo N 2 (by norm_num) (by omega)
      have hT3 := T_div_lo N 3 (by norm_num) (by omega)
      have hT5 := T_div_lo N 5 (by norm_num) (by omega)
      have hT30 := T_div_hi N hN1
      push_cast at hT2 hT3 hT5
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
      have hlog_sub (k : ℝ) (hk : 0 < k) :
          Real.log ((N : ℝ) / k) = Real.log N - Real.log k :=
        Real.log_div hN_pos.ne' hk.ne'
      rw [hlog_sub 2 (by norm_num)] at hT2
      rw [hlog_sub 3 (by norm_num)] at hT3
      rw [hlog_sub 5 (by norm_num)] at hT5
      rw [hlog_sub 30 (by norm_num)] at hT30
      have hcomb : T N - T (N / 2) - T (N / 3) - T (N / 5) + T (N / 30) ≤
          (1 / 2 * Real.log 2 + 1 / 3 * Real.log 3 + 1 / 5 * Real.log 5 -
            1 / 30 * Real.log 30) * (N : ℝ) + 5 * Real.log N + 9 := by
        linarith
      have hconst : 1 / 2 * Real.log 2 + 1 / 3 * Real.log 3 + 1 / 5 * Real.log 5 -
          1 / 30 * Real.log 30 ≤ 0.92130 := by linarith only [log6_eq, log30_eq, Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]
      have hmul : (1 / 2 * Real.log 2 + 1 / 3 * Real.log 3 + 1 / 5 * Real.log 5 -
          1 / 30 * Real.log 30) * (N : ℝ) ≤ 0.92130 * (N : ℝ) := by gcongr
      have hdiv6_le : ((N / 6 : ℕ) : ℝ) ≤ (N : ℝ) / 6 := Nat.cast_div_le
      have h11 : 1.1056 * ((N / 6 : ℕ) : ℝ) ≤ 1.1056 * ((N : ℝ) / 6) := by gcongr
      have hlog_div6_le : Real.log ((N / 6 : ℕ) : ℝ) ≤ Real.log ((N : ℝ) / 6) :=
        Real.log_le_log (by exact_mod_cast hdiv6_ge1) hdiv6_le
      have hlog_div6_nn : 0 ≤ Real.log ((N / 6 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hdiv6_ge1)
      have hsq_le : (Real.log ((N / 6 : ℕ) : ℝ)) ^ 2 ≤ (Real.log N - Real.log 6) ^ 2 := by
        rw [← hlog_sub 6 (by norm_num)]
        exact pow_le_pow_left₀ hlog_div6_nn hlog_div6_le 2
      have hlin_le : Real.log ((N / 6 : ℕ) : ℝ) ≤ Real.log N - Real.log 6 := by
        rw [← hlog_sub 6 (by norm_num)]; exact hlog_div6_le
      have hlog6_lo : 1.79 ≤ Real.log 6 := by linarith only [log6_eq, log30_eq, Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]
      have hlog6_hi : Real.log 6 ≤ 1.80 := by linarith only [log6_eq, log30_eq, Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]
      have hlogN_ge : 1.79 ≤ Real.log N := by
        have : Real.log 6 ≤ Real.log N := Real.log_le_log (by norm_num) (by exact_mod_cast hN6)
        linarith
      have hsq_expand : 2 * (Real.log N - Real.log 6) ^ 2 + 10 * (Real.log N - Real.log 6) +
          5 * Real.log N + 9 ≤ 2 * (Real.log N) ^ 2 + 10 * Real.log N := by
        nlinarith
      linarith

theorem theta_le_chebyshev (x : ℝ) (hx : 2 ≤ x) :
    θ x ≤ 1.1056 * x + 2 * (Real.log x) ^ 2 + 10 * Real.log x + 35 := by
  have hx0 : 0 ≤ x := by linarith
  have hfl1 : 1 ≤ ⌊x⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have hfl_pos : (0 : ℝ) < ⌊x⌋₊ := by exact_mod_cast hfl1
  have hfl_nn : 0 ≤ Real.log (⌊x⌋₊ : ℝ) := Real.log_nonneg (by exact_mod_cast hfl1)
  have hlog : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x := Real.log_le_log hfl_pos hfl_le
  have hsq : (Real.log (⌊x⌋₊ : ℝ)) ^ 2 ≤ (Real.log x) ^ 2 := pow_le_pow_left₀ hfl_nn hlog 2
  calc θ x = θ (⌊x⌋₊ : ℝ) := Chebyshev.theta_eq_theta_coe_floor x
    _ ≤ ψ (⌊x⌋₊ : ℝ) := Chebyshev.theta_le_psi _
    _ ≤ 1.1056 * (⌊x⌋₊ : ℝ) + 2 * (Real.log (⌊x⌋₊ : ℝ)) ^ 2 + 10 * Real.log (⌊x⌋₊ : ℝ) + 35 :=
        psi_le_chebyshev ⌊x⌋₊ hfl1
    _ ≤ 1.1056 * x + 2 * (Real.log x) ^ 2 + 10 * Real.log x + 35 := by gcongr

private lemma psi_rpow_le {x : ℝ} (hx : 2 ≤ x) {k : ℕ} (hk : 2 ≤ k) :
    ψ (x ^ ((k : ℝ)⁻¹)) ≤
      1.1056 * (x ^ ((k : ℝ)⁻¹)) + 2 * (Real.log x / k) ^ 2 + 10 * (Real.log x / k) + 35 := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  set y := x ^ ((k : ℝ)⁻¹)
  by_cases hy2 : y < 2
  · rw [Chebyshev.psi_eq_zero_of_lt_two hy2]
    have h1 : 0 ≤ y := Real.rpow_nonneg (by linarith) _
    have h2 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    positivity
  · push Not at hy2
    have hy0 : 0 ≤ y := by linarith
    have hfl1 : 1 ≤ ⌊y⌋₊ := Nat.floor_pos.mpr (by linarith)
    have hfl_le : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0
    have hfl_pos : (0 : ℝ) < ⌊y⌋₊ := by exact_mod_cast hfl1
    have hfl_nn : 0 ≤ Real.log (⌊y⌋₊ : ℝ) := Real.log_nonneg (by exact_mod_cast hfl1)
    have hlog_y : Real.log y = Real.log x / k := by
      rw [show y = x ^ ((k : ℝ)⁻¹) from rfl, Real.log_rpow (by linarith), inv_mul_eq_div]
    have hlog_le : Real.log (⌊y⌋₊ : ℝ) ≤ Real.log x / k :=
      (Real.log_le_log hfl_pos hfl_le).trans_eq hlog_y
    have hsq : (Real.log (⌊y⌋₊ : ℝ)) ^ 2 ≤ (Real.log x / k) ^ 2 :=
      pow_le_pow_left₀ hfl_nn hlog_le 2
    calc ψ y = ψ (⌊y⌋₊ : ℝ) := Chebyshev.psi_eq_psi_coe_floor y
      _ ≤ 1.1056 * (⌊y⌋₊ : ℝ) + 2 * (Real.log (⌊y⌋₊ : ℝ)) ^ 2 + 10 * Real.log (⌊y⌋₊ : ℝ) + 35 :=
          psi_le_chebyshev ⌊y⌋₊ hfl1
      _ ≤ 1.1056 * y + 2 * (Real.log x / k) ^ 2 + 10 * (Real.log x / k) + 35 := by gcongr

private lemma cheb_coeff_le_one (x : ℕ) :
    (x : ℤ) - (x / 2 : ℕ) - (x / 3 : ℕ) - (x / 5 : ℕ) + (x / 30 : ℕ) ≤ 1 := by omega

theorem theta_ge_chebyshev (x : ℝ) (hx : 2 ≤ x) :
    0.9212 * x - 1.1056 * √x - 2.2112 * (x ^ ((1 : ℝ) / 3)) -
      0.81 * (Real.log x) ^ 2 - 14.4 * Real.log x - 115 ≤ θ x := by
  have hx0 : 0 ≤ x := by linarith
  set N := ⌊x⌋₊
  have hN2 : 2 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hN1 : 1 ≤ N := by omega
  have hT_le : T N - T (N / 2) - T (N / 3) - T (N / 5) + T (N / 30) ≤ ψ N := by
    have hexpand (m : ℕ) (hm : m ≤ N) :
        T m = ∑ d ∈ Finset.Icc 1 N, Λ d * ((m / d : ℕ) : ℝ) := by
      rw [T_eq_sum_vonMangoldt]
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right hm) fun d hd hnd => ?_
      simp only [Finset.mem_Icc, not_and, not_le] at hnd hd
      rw [Nat.div_eq_of_lt (hnd hd.1), Nat.cast_zero, mul_zero]
    rw [hexpand N le_rfl, hexpand (N / 2) (Nat.div_le_self N 2),
      hexpand (N / 3) (Nat.div_le_self N 3), hexpand (N / 5) (Nat.div_le_self N 5),
      hexpand (N / 30) (Nat.div_le_self N 30)]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    have hdiv_eq (k d : ℕ) : N / k / d = N / d / k := by
      rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
    calc ∑ d ∈ Finset.Icc 1 N, (Λ d * ((N / d : ℕ) : ℝ) - Λ d * ((N / 2 / d : ℕ) : ℝ) -
            Λ d * ((N / 3 / d : ℕ) : ℝ) - Λ d * ((N / 5 / d : ℕ) : ℝ) + Λ d * ((N / 30 / d : ℕ) : ℝ))
        = ∑ d ∈ Finset.Icc 1 N, Λ d *
            ((((N / d : ℕ) : ℤ) - ((N / d / 2 : ℕ) : ℤ) - ((N / d / 3 : ℕ) : ℤ) -
              ((N / d / 5 : ℕ) : ℤ) + ((N / d / 30 : ℕ) : ℤ) : ℤ) : ℝ) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [hdiv_eq 2 d, hdiv_eq 3 d, hdiv_eq 5 d, hdiv_eq 30 d]
          simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast]; ring
      _ ≤ ∑ d ∈ Finset.Icc 1 N, Λ d := by
          refine Finset.sum_le_sum fun d _ => ?_
          have h1 : ((((N / d : ℕ) : ℤ) - ((N / d / 2 : ℕ) : ℤ) - ((N / d / 3 : ℕ) : ℤ) -
              ((N / d / 5 : ℕ) : ℤ) + ((N / d / 30 : ℕ) : ℤ) : ℤ) : ℝ) ≤ 1 := by
            exact_mod_cast cheb_coeff_le_one (N / d)
          exact mul_le_of_le_one_right vonMangoldt_nonneg h1
      _ = ψ N := by
          rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast N]
          have h0 : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
            ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [h0, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  have hTn := T_bound_lo N
  have hT2 := T_bound_hi (N / 2) (Nat.div_pos hN2 (by norm_num))
  have hT3 : T (N / 3) ≤ ((N : ℝ) / 3) * Real.log ((N : ℝ) / 3) - (N : ℝ) / 3 + Real.log N + 3 := by
    by_cases h3 : N < 3
    · rw [Nat.div_eq_of_lt h3]
      simp only [T, Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.sum_empty]
      have hlog3 : Real.log 3 ≤ 1.11 := by linarith only [log6_eq, log30_eq, Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
      have : -Real.log 3 ≤ Real.log ((N : ℝ) / 3) := by
        rw [Real.log_div hN_pos.ne' (by norm_num)]; linarith [Real.log_nonneg (by exact_mod_cast hN1 : (1 : ℝ) ≤ N)]
      have : (N : ℝ) / 3 ≤ 1 := by rw [div_le_one (by norm_num)]; exact_mod_cast h3.le
      have : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
      nlinarith [show (0 : ℝ) ≤ (N : ℝ) / 3 by positivity]
    · push Not at h3
      have hm1 : 1 ≤ N / 3 := Nat.div_pos h3 (by norm_num)
      have hhi := T_bound_hi (N / 3) hm1
      have hm_le : ((N / 3 : ℕ) : ℝ) ≤ (N : ℝ) / 3 := Nat.cast_div_le
      have hm_pos : (0 : ℝ) < ((N / 3 : ℕ) : ℝ) := by exact_mod_cast hm1
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
      have h0 : 0 ≤ Real.log ((N : ℝ) / 3) := by
        apply Real.log_nonneg; rw [one_le_div (by norm_num)]; exact_mod_cast h3
      have hlog_m : Real.log ((N / 3 : ℕ) : ℝ) ≤ Real.log ((N : ℝ) / 3) := Real.log_le_log hm_pos hm_le
      have hlog_n : Real.log ((N : ℝ) / 3) ≤ Real.log N :=
        Real.log_le_log (by positivity) (div_le_self hN_pos.le (by norm_num))
      have h1 : ((N / 3 : ℕ) : ℝ) * Real.log ((N / 3 : ℕ) : ℝ) ≤
          ((N : ℝ) / 3) * Real.log ((N : ℝ) / 3) := by
        calc ((N / 3 : ℕ) : ℝ) * Real.log ((N / 3 : ℕ) : ℝ)
            ≤ ((N / 3 : ℕ) : ℝ) * Real.log ((N : ℝ) / 3) := by gcongr
          _ ≤ ((N : ℝ) / 3) * Real.log ((N : ℝ) / 3) := by gcongr
      have h2 : (N : ℝ) / 3 - 1 < ((N / 3 : ℕ) : ℝ) := by
        have : N < 3 * (N / 3 + 1) := by linarith [Nat.lt_div_mul_add (by norm_num : 0 < 3) (a := N)]
        rw [sub_lt_iff_lt_add, div_lt_iff₀ (by norm_num)]; exact_mod_cast (by linarith : N < (N / 3 + 1) * 3)
      linarith
  have hT5 : T (N / 5) ≤ ((N : ℝ) / 5) * Real.log ((N : ℝ) / 5) - (N : ℝ) / 5 + Real.log N + 3 := by
    by_cases h5 : N < 5
    · rw [Nat.div_eq_of_lt h5]
      simp only [T, Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.sum_empty]
      have hlog5 : Real.log 5 ≤ 1.62 := by linarith only [log6_eq, log30_eq, Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
      have : -Real.log 5 ≤ Real.log ((N : ℝ) / 5) := by
        rw [Real.log_div hN_pos.ne' (by norm_num)]; linarith [Real.log_nonneg (by exact_mod_cast hN1 : (1 : ℝ) ≤ N)]
      have : (N : ℝ) / 5 ≤ 1 := by rw [div_le_one (by norm_num)]; exact_mod_cast h5.le
      have : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
      nlinarith [show (0 : ℝ) ≤ (N : ℝ) / 5 by positivity]
    · push Not at h5
      have hm1 : 1 ≤ N / 5 := Nat.div_pos h5 (by norm_num)
      have hhi := T_bound_hi (N / 5) hm1
      have hm_le : ((N / 5 : ℕ) : ℝ) ≤ (N : ℝ) / 5 := Nat.cast_div_le
      have hm_pos : (0 : ℝ) < ((N / 5 : ℕ) : ℝ) := by exact_mod_cast hm1
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
      have h0 : 0 ≤ Real.log ((N : ℝ) / 5) := by
        apply Real.log_nonneg; rw [one_le_div (by norm_num)]; exact_mod_cast h5
      have hlog_m : Real.log ((N / 5 : ℕ) : ℝ) ≤ Real.log ((N : ℝ) / 5) := Real.log_le_log hm_pos hm_le
      have hlog_n : Real.log ((N : ℝ) / 5) ≤ Real.log N :=
        Real.log_le_log (by positivity) (div_le_self hN_pos.le (by norm_num))
      have h1 : ((N / 5 : ℕ) : ℝ) * Real.log ((N / 5 : ℕ) : ℝ) ≤
          ((N : ℝ) / 5) * Real.log ((N : ℝ) / 5) := by
        calc ((N / 5 : ℕ) : ℝ) * Real.log ((N / 5 : ℕ) : ℝ)
            ≤ ((N / 5 : ℕ) : ℝ) * Real.log ((N : ℝ) / 5) := by gcongr
          _ ≤ ((N : ℝ) / 5) * Real.log ((N : ℝ) / 5) := by gcongr
      have h2 : (N : ℝ) / 5 - 1 < ((N / 5 : ℕ) : ℝ) := by
        have : N < 5 * (N / 5 + 1) := by linarith [Nat.lt_div_mul_add (by norm_num : 0 < 5) (a := N)]
        rw [sub_lt_iff_lt_add, div_lt_iff₀ (by norm_num)]; exact_mod_cast (by linarith : N < (N / 5 + 1) * 5)
      linarith
  have hT30 : ((N : ℝ) / 30) * Real.log ((N : ℝ) / 30) - (N : ℝ) / 30 - Real.log N - 1 ≤ T (N / 30) := by
    by_cases h30 : N < 30
    · have : T (N / 30) = 0 := by
        rw [Nat.div_eq_of_lt h30]
        simp [T]
      rw [this]
      have hlog_neg : Real.log ((N : ℝ) / 30) ≤ 0 := by
        apply Real.log_nonpos (by positivity)
        rw [div_le_one (by norm_num)]; exact_mod_cast h30.le
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
      have h1 : ((N : ℝ) / 30) * Real.log ((N : ℝ) / 30) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog_neg
      have h2 : (N : ℝ) / 30 ≤ 1 := by rw [div_le_one (by norm_num)]; exact_mod_cast h30.le
      have h3 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
      linarith
    · exact T_div_lo N 30 (by norm_num) (by omega)
  have hT2' : T (N / 2) ≤ ((N : ℝ) / 2) * Real.log ((N : ℝ) / 2) - (N : ℝ) / 2 + Real.log N + 2 := by
    have hm1 : 1 ≤ N / 2 := Nat.div_pos hN2 (by norm_num)
    have hm_le : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2 := Nat.cast_div_le
    have hm_pos : (0 : ℝ) < ((N / 2 : ℕ) : ℝ) := by exact_mod_cast hm1
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
    have h0 : 0 ≤ Real.log ((N : ℝ) / 2) := by
      apply Real.log_nonneg; rw [one_le_div (by norm_num)]; exact_mod_cast hN2
    have hlog_m : Real.log ((N / 2 : ℕ) : ℝ) ≤ Real.log ((N : ℝ) / 2) := Real.log_le_log hm_pos hm_le
    have hlog_n : Real.log ((N : ℝ) / 2) ≤ Real.log N :=
      Real.log_le_log (by positivity) (div_le_self hN_pos.le (by norm_num))
    have h1 : ((N / 2 : ℕ) : ℝ) * Real.log ((N / 2 : ℕ) : ℝ) ≤
        ((N : ℝ) / 2) * Real.log ((N : ℝ) / 2) := by
      calc ((N / 2 : ℕ) : ℝ) * Real.log ((N / 2 : ℕ) : ℝ)
          ≤ ((N / 2 : ℕ) : ℝ) * Real.log ((N : ℝ) / 2) := by gcongr
        _ ≤ ((N : ℝ) / 2) * Real.log ((N : ℝ) / 2) := by gcongr
    have h2 : (N : ℝ) / 2 - 1 < ((N / 2 : ℕ) : ℝ) := by
      have : N < 2 * (N / 2 + 1) := by linarith [Nat.lt_div_mul_add (by norm_num : 0 < 2) (a := N)]
      rw [sub_lt_iff_lt_add, div_lt_iff₀ (by norm_num)]; exact_mod_cast (by linarith : N < (N / 2 + 1) * 2)
    linarith
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hlog_sub (k : ℝ) (hk : 0 < k) : Real.log ((N : ℝ) / k) = Real.log N - Real.log k :=
    Real.log_div hN_pos.ne' hk.ne'
  rw [hlog_sub 2 (by norm_num)] at hT2'
  rw [hlog_sub 3 (by norm_num)] at hT3
  rw [hlog_sub 5 (by norm_num)] at hT5
  rw [hlog_sub 30 (by norm_num)] at hT30
  have hconst : 0.9212 ≤ 1 / 2 * Real.log 2 + 1 / 3 * Real.log 3 + 1 / 5 * Real.log 5 -
      1 / 30 * Real.log 30 := by linarith only [log6_eq, log30_eq, Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]
  have hmul : 0.9212 * (N : ℝ) ≤ (1 / 2 * Real.log 2 + 1 / 3 * Real.log 3 + 1 / 5 * Real.log 5 -
      1 / 30 * Real.log 30) * (N : ℝ) := by gcongr
  have hpsi_ge : 0.9212 * (N : ℝ) - 4 * Real.log N - 9 ≤ ψ N := by linarith
  have hcp := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  have h2 := psi_rpow_le hx (k := 2) (by norm_num)
  have h3 := psi_rpow_le hx (k := 3) (by norm_num)
  have h5 := psi_rpow_le hx (k := 5) (by norm_num)
  have h5_le_3 : x ^ ((5 : ℝ)⁻¹) ≤ x ^ ((3 : ℝ)⁻¹) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  norm_num at hcp h2 h3 h5 h5_le_3
  have h2_sqrt : x ^ (1 / 2 : ℝ) = √x := (Real.sqrt_eq_rpow x).symm
  rw [h2_sqrt] at h2 hcp
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0
  have hxN : x - 1 < (N : ℝ) := Nat.lt_floor_add_one x |> fun h => by linarith
  have hlogN : Real.log N ≤ Real.log x := Real.log_le_log hN_pos hNx
  have hpsi_eq : ψ x = ψ (N : ℝ) := Chebyshev.psi_eq_psi_coe_floor x
  have htheta_eq : θ x = θ (N : ℝ) := Chebyshev.theta_eq_theta_coe_floor x
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hsq_nn : 0 ≤ (Real.log x) ^ 2 := sq_nonneg _
  linarith

end ChebyshevBound

namespace SuranyiAsymptotic

open Real Chebyshev

def lowDeficitTQ : ℕ → ℚ
  | 1 => 0.81718
  | 2 => 0.63436
  | 3 => 0.5308
  | 4 => 0.3687
  | 5 => 0.2836
  | 6 => 0.2295
  | 7 => 0.1915
  | 8 => 0.1630
  | 9 => 0.1407
  | 10 => 0.1226
  | 11 => 0.1076
  | 12 => 0.0948
  | 13 => 0.0836
  | 14 => 0.0739
  | 15 => 0.0651
  | 16 => 0.0573
  | 17 => 0.0501
  | 18 => 0.0435
  | 19 => 0.0375
  | 20 => 0.0318
  | 21 => 0.0265
  | 22 => 0.0215
  | 23 => 0.0168
  | 24 => 0.0123
  | 25 => 0.0080
  | 26 => 0.0039
  | _ => 0

def lowDeficitFQ : ℕ → ℚ
  | 1 => 0.64899
  | 2 => 0.29798
  | 3 => 0.4033
  | 4 => 0.2802
  | 5 => 0.2155
  | 6 => 0.1744
  | 7 => 0.1455
  | 8 => 0.1239
  | 9 => 0.1070
  | 10 => 0.0932
  | 11 => 0.0818
  | 12 => 0.0720
  | 13 => 0.0636
  | 14 => 0.0562
  | 15 => 0.0495
  | 16 => 0.0436
  | 17 => 0.0381
  | 18 => 0.0332
  | 19 => 0.0285
  | 20 => 0.0242
  | 21 => 0.0202
  | 22 => 0.0164
  | 23 => 0.0128
  | 24 => 0.0094
  | 25 => 0.0062
  | 26 => 0.0030
  | _ => 0

noncomputable def lowDeficitT (v : ℕ) : ℝ := (lowDeficitTQ v : ℝ)
noncomputable def lowDeficitF (v : ℕ) : ℝ := (lowDeficitFQ v : ℝ)

lemma lowDeficitTQ_nonneg (v : ℕ) : 0 ≤ lowDeficitTQ v := by
  unfold lowDeficitTQ; split <;> first | omega | norm_num

lemma lowDeficitFQ_nonneg (v : ℕ) : 0 ≤ lowDeficitFQ v := by
  unfold lowDeficitFQ; split <;> first | omega | norm_num

lemma lowDeficitTQ_le (v : ℕ) : lowDeficitTQ v ≤ 0.81718 := by
  unfold lowDeficitTQ; split <;> first | omega | norm_num

lemma lowDeficitFQ_le (v : ℕ) : lowDeficitFQ v ≤ 0.64899 := by
  unfold lowDeficitFQ; split <;> first | omega | norm_num

lemma lowDeficitTQ_of_ge {v : ℕ} (hv : 27 ≤ v) : lowDeficitTQ v = 0 := by
  unfold lowDeficitTQ; split <;> first | omega | norm_num

lemma lowDeficitFQ_of_ge {v : ℕ} (hv : 27 ≤ v) : lowDeficitFQ v = 0 := by
  unfold lowDeficitFQ; split <;> first | omega | norm_num

noncomputable def blockDeficit (Q L : ℕ) (swap : Bool) (p : ℕ) : ℝ :=
  if swap then lowDeficitF (Q.factorization p) + lowDeficitT (L.factorization p)
  else lowDeficitT (Q.factorization p) + lowDeficitF (L.factorization p)

lemma blockDeficit_nonneg (Q L : ℕ) (swap : Bool) (p : ℕ) : 0 ≤ blockDeficit Q L swap p := by
  unfold blockDeficit lowDeficitT lowDeficitF
  cases swap
  · exact add_nonneg (by exact_mod_cast lowDeficitTQ_nonneg _) (by exact_mod_cast lowDeficitFQ_nonneg _)
  · exact add_nonneg (by exact_mod_cast lowDeficitFQ_nonneg _) (by exact_mod_cast lowDeficitTQ_nonneg _)

lemma blockDeficit_zero {Q L : ℕ} (swap : Bool) {p : ℕ}
    (hQ : Q.factorization p = 0) (hL : L.factorization p = 0) :
    blockDeficit Q L swap p = 0 := by
  unfold blockDeficit lowDeficitT lowDeficitF
  rw [hQ, hL]
  split_ifs <;> norm_num [lowDeficitTQ, lowDeficitFQ]

lemma blockDeficit_le_max {Q L p : ℕ} (hcop : Nat.Coprime Q L) (swap : Bool) (hp : Nat.Prime p) :
    blockDeficit Q L swap p ≤ 0.81718 := by
  unfold blockDeficit lowDeficitT lowDeficitF
  have hTle : (lowDeficitTQ (Q.factorization p) : ℝ) ≤ 0.81718 :=
    (by exact_mod_cast lowDeficitTQ_le _ : (lowDeficitTQ _ : ℝ) ≤ ((0.81718 : ℚ) : ℝ)).trans (by norm_num)
  have hFle : (lowDeficitFQ (Q.factorization p) : ℝ) ≤ 0.81718 :=
    (by exact_mod_cast (lowDeficitFQ_le _).trans (by norm_num : (0.64899 : ℚ) ≤ 0.81718) :
      (lowDeficitFQ _ : ℝ) ≤ ((0.81718 : ℚ) : ℝ)).trans (by norm_num)
  have hTleL : (lowDeficitTQ (L.factorization p) : ℝ) ≤ 0.81718 :=
    (by exact_mod_cast lowDeficitTQ_le _ : (lowDeficitTQ _ : ℝ) ≤ ((0.81718 : ℚ) : ℝ)).trans (by norm_num)
  have hFleL : (lowDeficitFQ (L.factorization p) : ℝ) ≤ 0.81718 :=
    (by exact_mod_cast (lowDeficitFQ_le _).trans (by norm_num : (0.64899 : ℚ) ≤ 0.81718) :
      (lowDeficitFQ _ : ℝ) ≤ ((0.81718 : ℚ) : ℝ)).trans (by norm_num)
  by_cases hQ : p ∣ Q
  · have hL : ¬ p ∣ L := fun h => hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hQ h)
    rw [Nat.factorization_eq_zero_of_not_dvd hL]
    cases swap
    · have h0 : lowDeficitFQ 0 = 0 := by norm_num [lowDeficitFQ]
      simp only [Bool.false_eq_true, ite_false, h0, Rat.cast_zero, add_zero]
      exact hTle
    · have h0 : lowDeficitTQ 0 = 0 := by norm_num [lowDeficitTQ]
      simp only [ite_true, h0, Rat.cast_zero, add_zero]
      exact hFle
  · rw [Nat.factorization_eq_zero_of_not_dvd hQ]
    cases swap
    · have h0 : lowDeficitTQ 0 = 0 := by norm_num [lowDeficitTQ]
      simp only [Bool.false_eq_true, ite_false, h0, Rat.cast_zero, zero_add]
      exact hFleL
    · have h0 : lowDeficitFQ 0 = 0 := by norm_num [lowDeficitFQ]
      simp only [ite_true, h0, Rat.cast_zero, zero_add]
      exact hTleL

lemma log_factorial_ge (A : ℕ) : (A : ℝ) * Real.log A - A ≤ Real.log (A.factorial) := by
  have hT : Real.log (A.factorial) = ChebyshevBound.T A := by
    induction A with
    | zero => simp [ChebyshevBound.T]
    | succ n ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
        ChebyshevBound.T_succ, ih, add_comm]
      push_cast; rfl
  rw [hT]
  exact ChebyshevBound.T_bound_lo A

structure BlockEntry where
  w : ℕ
  Q : ℕ
  L : ℕ
  swap : Bool

def blocks (B : ℕ) : ℕ → List BlockEntry
  | 0 => []
  | 1 => []
  | 2 => [⟨1, B + 1, B + 2, false⟩, ⟨1, B + 1, B + 2, true⟩]
  | 3 => [⟨2, (B + 1) * (B + 3), (B + 2) ^ 2, true⟩]
  | 4 => [⟨1, (B + 1) * (B + 3), (B + 2) ^ 2, true⟩,
          ⟨1, (B + 2) * (B + 4), (B + 3) ^ 2, true⟩]
  | 5 => [⟨2, (B + 1) * (B + 3), (B + 2) ^ 2, true⟩,
          ⟨1, B + 4, B + 5, false⟩, ⟨1, B + 4, B + 5, true⟩,
          ⟨1, B + 1, B + 2, false⟩, ⟨1, B + 1, B + 2, true⟩,
          ⟨2, (B + 3) * (B + 5), (B + 4) ^ 2, true⟩]
  | k' + 6 =>
      let w := if (k' + 6) % 3 = 2 then 4 else 2
      ⟨w, (B + 1) * (B + 3), (B + 2) ^ 2, true⟩ :: blocks (B + 3) (k' + 3)

lemma blocks_valid (B k : ℕ) : ∀ e ∈ blocks B k, 1 + e.Q = e.L ∧ 0 < e.Q ∧ 0 < e.L := by
  induction k using Nat.strong_induction_on generalizing B with
  | h k ih =>
    match k with
    | 0 | 1 => simp [blocks]
    | 2 =>
      intro e he
      simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> exact ⟨by ring, by positivity, by positivity⟩
    | 3 =>
      intro e he
      simp only [blocks, List.mem_singleton] at he
      subst he; exact ⟨by ring, by positivity, by positivity⟩
    | 4 =>
      intro e he
      simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> exact ⟨by ring, by positivity, by positivity⟩
    | 5 =>
      intro e he
      simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by ring, by positivity, by positivity⟩
      · exact ⟨by ring, by positivity, by positivity⟩
      · exact ⟨by ring, by positivity, by positivity⟩
      · exact ⟨by ring, by positivity, by positivity⟩
      · exact ⟨by ring, by positivity, by positivity⟩
      · exact ⟨by ring, by positivity, by positivity⟩
    | k' + 6 =>
      intro e he
      simp only [blocks, List.mem_cons] at he
      rcases he with rfl | he'
      · exact ⟨by ring, by positivity, by positivity⟩
      · exact ih (k' + 3) (by omega) (B + 3) e he'

def sumW : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 2
  | 3 => 2
  | 4 => 2
  | 5 => 8
  | k' + 6 => (if (k' + 6) % 3 = 2 then 4 else 2) + sumW (k' + 3)

lemma sumW_eq_foldl_real (B k : ℕ) : (blocks B k).foldl (fun acc e => acc + (e.w : ℝ)) 0 = (sumW k : ℝ) := by
  have hadd (l : List BlockEntry) (init : ℝ) :
      l.foldl (fun acc e => acc + (e.w : ℝ)) init = init + l.foldl (fun acc e => acc + (e.w : ℝ)) 0 := by
    induction l generalizing init with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, zero_add]
      rw [ih (init + (x.w : ℝ)), ih (x.w : ℝ)]; ring
  induction k using Nat.strong_induction_on generalizing B with
  | h k ih =>
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 => simp [blocks, sumW]; try norm_num
    | k' + 6 =>
      simp only [blocks, sumW, List.foldl_cons, zero_add]
      rw [hadd, ih (k' + 3) (by omega) (B + 3)]
      push_cast; ring

lemma sumW_bounds (k : ℕ) :
    (k % 3 = 0 → 3 ≤ k → sumW k = 2 * (k / 3)) ∧
    (k % 3 = 1 → 4 ≤ k → sumW k = 2 * ((k - 1) / 3)) ∧
    (k % 3 = 2 → 5 ≤ k → sumW k = 4 * ((k + 1) / 3)) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 | 1 | 2 => refine ⟨fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩
    | 3 => refine ⟨fun _ _ => by simp [sumW], fun h => by omega, fun h => by omega⟩
    | 4 => refine ⟨fun h => by omega, fun _ _ => by simp [sumW], fun h => by omega⟩
    | 5 => refine ⟨fun h => by omega, fun h => by omega, fun _ _ => by simp [sumW]⟩
    | k' + 6 =>
      have ⟨h0, h1, h2⟩ := ih (k' + 3) (by omega)
      refine ⟨fun hm _ => ?_, fun hm _ => ?_, fun hm _ => ?_⟩
      · have := h0 (by omega) (by omega); simp only [sumW]; split_ifs <;> omega
      · have := h1 (by omega) (by omega); simp only [sumW]; split_ifs <;> omega
      · have := h2 (by omega) (by omega); simp only [sumW]; split_ifs <;> omega

def logWeight : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 2
  | 3 => 4
  | 4 => 4
  | 5 => 12
  | k' + 6 => (if (k' + 6) % 3 = 2 then 8 else 4) + logWeight (k' + 3)

lemma blocks_log_sum_ge (B k : ℕ) (hB : 1 ≤ B) :
    (logWeight k : ℝ) * Real.log (B + 1) ≤ (blocks B k).foldl (fun acc e => acc + (e.w : ℝ) * Real.log e.Q) 0 := by
  have hadd (l : List BlockEntry) (init : ℝ) :
      l.foldl (fun acc e => acc + (e.w : ℝ) * Real.log e.Q) init =
        init + l.foldl (fun acc e => acc + (e.w : ℝ) * Real.log e.Q) 0 := by
    induction l generalizing init with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, zero_add]
      rw [ih (init + (x.w : ℝ) * Real.log x.Q), ih ((x.w : ℝ) * Real.log x.Q)]
      ring
  have hlog_ge (B₀ n : ℕ) (hB₀ : 1 ≤ B₀) (hn : B₀ + 1 ≤ n) : Real.log (B₀ + 1) ≤ Real.log n :=
    Real.log_le_log (by positivity) (by exact_mod_cast hn)
  have hmul_ge (B₀ a b : ℕ) (hB₀ : 1 ≤ B₀) (ha : B₀ + 1 ≤ a) (hb : B₀ + 1 ≤ b) :
      2 * Real.log (B₀ + 1) ≤ Real.log ((a : ℝ) * (b : ℝ)) := by
    have ha0 : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
    have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    rw [Real.log_mul ha0.ne' hb0.ne']
    linarith [hlog_ge B₀ a hB₀ ha, hlog_ge B₀ b hB₀ hb]
  induction k using Nat.strong_induction_on generalizing B with
  | h k ih =>
    match k with
    | 0 | 1 => simp [blocks, logWeight]
    | 2 =>
      simp only [blocks, logWeight, List.foldl_cons, List.foldl_nil, zero_add, Nat.cast_one, one_mul]
      push_cast; norm_num; linarith
    | 3 =>
      simp only [blocks, logWeight, List.foldl_cons, List.foldl_nil, zero_add]
      have h13 := hmul_ge B (B + 1) (B + 3) hB (by omega) (by omega)
      push_cast at h13 ⊢; linarith
    | 4 =>
      simp only [blocks, logWeight, List.foldl_cons, List.foldl_nil, zero_add]
      have h13 := hmul_ge B (B + 1) (B + 3) hB (by omega) (by omega)
      have h24 := hmul_ge B (B + 2) (B + 4) hB (by omega) (by omega)
      push_cast at h13 h24 ⊢; linarith
    | 5 =>
      simp only [blocks, logWeight, List.foldl_cons, List.foldl_nil, zero_add]
      have h13 := hmul_ge B (B + 1) (B + 3) hB (by omega) (by omega)
      have h4 := hlog_ge B (B + 4) hB (by omega)
      have h1 := hlog_ge B (B + 1) hB (by omega)
      have h35 := hmul_ge B (B + 3) (B + 5) hB (by omega) (by omega)
      push_cast at h13 h4 h1 h35 ⊢; linarith
    | k' + 6 =>
      simp only [blocks, logWeight, List.foldl_cons, zero_add]
      rw [hadd]
      have ih' := ih (k' + 3) (by omega) (B + 3) (by omega)
      have hmul3 := hmul_ge B (B + 1) (B + 3) hB (by omega) (by omega)
      have hB4 : Real.log (B + 1) ≤ Real.log ((B + 3 : ℕ) + 1) := by
        apply Real.log_le_log (by positivity); push_cast; linarith
      have hlw : (logWeight (k' + 3) : ℝ) * Real.log (B + 1) ≤
          (logWeight (k' + 3) : ℝ) * Real.log ((B + 3 : ℕ) + 1) := by gcongr
      split_ifs with hmod <;> (push_cast at hmul3 ih' hB4 hlw ⊢; linarith)

lemma logWeight_eq_mod (k : ℕ) :
    (k = 2 → logWeight k = 2) ∧
    (k % 3 = 0 → 3 ≤ k → 3 * logWeight k = 4 * k) ∧
    (k % 3 = 1 → 4 ≤ k → 3 * logWeight k = 4 * k - 4) ∧
    (k % 3 = 2 → 5 ≤ k → 3 * logWeight k = 8 * k - 4) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 | 1 => refine ⟨fun h => by omega, fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩
    | 2 => refine ⟨fun _ => by simp [logWeight], fun h => by omega, fun _ h => by omega, fun _ h => by omega⟩
    | 3 => refine ⟨fun h => by omega, fun _ _ => by simp [logWeight], fun h => by omega, fun _ h => by omega⟩
    | 4 => refine ⟨fun h => by omega, fun h => by omega, fun _ _ => by simp [logWeight], fun h => by omega⟩
    | 5 => refine ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ _ => by simp [logWeight]⟩
    | k' + 6 =>
      have ⟨_, h0, h1, h2⟩ := ih (k' + 3) (by omega)
      refine ⟨fun h => by omega, fun hm _ => ?_, fun hm _ => ?_, fun hm _ => ?_⟩
      · have := h0 (by omega) (by omega); simp only [logWeight]; split_ifs <;> omega
      · have := h1 (by omega) (by omega); simp only [logWeight]; split_ifs <;> omega
      · have := h2 (by omega) (by omega); simp only [logWeight]; split_ifs <;> omega

noncomputable def blockPrimeSum (B k : ℕ) : ℝ :=
  (blocks B k).foldl (fun acc e =>
    acc + (e.w : ℝ) * ∑ q ∈ ((e.Q * e.L).primeFactors : Finset ℕ), blockDeficit e.Q e.L e.swap q * Real.log (q : ℝ)) 0

private lemma foldl_add_const {α : Type*} (l : List α) (f : α → ℝ) (init : ℝ) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (init + f x), ih (f x)]
    ring

private lemma blocks_dvd_prod_sq (B k : ℕ) :
    ∀ e ∈ blocks B k, e.Q * e.L ∣ (∏ i ∈ Finset.range k, (B + 1 + i)) ^ 2 := by
  induction k using Nat.strong_induction_on generalizing B with
  | h k ih =>
    match k with
    | 0 | 1 => simp [blocks]
    | 2 =>
      intro e he
      simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;>
        · simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
          exact dvd_pow_self _ (by norm_num)
    | 3 =>
      intro e he
      simp only [blocks, List.mem_singleton] at he
      subst he
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      refine ⟨(B + 1) * (B + 3), by ring⟩
    | 4 =>
      intro e he
      simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at he
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      rcases he with rfl | rfl
      · exact ⟨(B + 1) * (B + 3) * (B + 4) ^ 2, by ring⟩
      · exact ⟨(B + 1) ^ 2 * (B + 2) * (B + 4), by ring⟩
    | 5 =>
      intro e he
      simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at he
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨(B + 1) * (B + 3) * (B + 4) ^ 2 * (B + 5) ^ 2, by ring⟩
      · exact ⟨(B + 1) ^ 2 * (B + 2) ^ 2 * (B + 3) ^ 2 * (B + 4) * (B + 5), by ring⟩
      · exact ⟨(B + 1) ^ 2 * (B + 2) ^ 2 * (B + 3) ^ 2 * (B + 4) * (B + 5), by ring⟩
      · exact ⟨(B + 1) * (B + 2) * (B + 3) ^ 2 * (B + 4) ^ 2 * (B + 5) ^ 2, by ring⟩
      · exact ⟨(B + 1) * (B + 2) * (B + 3) ^ 2 * (B + 4) ^ 2 * (B + 5) ^ 2, by ring⟩
      · exact ⟨(B + 1) ^ 2 * (B + 2) ^ 2 * (B + 3) * (B + 5), by ring⟩
    | k' + 6 =>
      intro e he
      simp only [blocks, List.mem_cons] at he
      have hsplit : ∏ i ∈ Finset.range (k' + 6), (B + 1 + i) =
          (∏ i ∈ Finset.range 3, (B + 1 + i)) * (∏ i ∈ Finset.range (k' + 3), (B + 3 + 1 + i)) := by
        rw [show k' + 6 = 3 + (k' + 3) by omega, Finset.prod_range_add]
        congr 1; refine Finset.prod_congr rfl fun i _ => by omega
      rw [hsplit, mul_pow]
      rcases he with rfl | he'
      · refine dvd_mul_of_dvd_left ?_ _
        simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
        exact ⟨(B + 1) * (B + 3), by ring⟩
      · exact dvd_mul_of_dvd_right (ih (k' + 3) (by omega) (B + 3) e he') _

private lemma prod_consec_prime_unique {B k p i j : ℕ} (hp : Nat.Prime p) (hpk : k < p)
    (hi : i < k) (hj : j < k) (hpi : p ∣ B + 1 + i) (hpj : p ∣ B + 1 + j) : i = j := by
  by_contra hne
  wlog hij : i < j with H
  · exact H hp hpk hj hi hpj hpi (Ne.symm hne) (by omega)
  have hdvd : p ∣ (j - i) := by
    have h1 : (B + 1 + j) - (B + 1 + i) = j - i := by omega
    rw [← h1]
    exact Nat.dvd_sub hpj hpi
  have hle := Nat.le_of_dvd (by omega) hdvd
  omega

def D_avg2Q (v : ℕ) : ℚ := lowDeficitTQ v + lowDeficitFQ v
def D_ov4Q (v : ℕ) : ℚ := lowDeficitFQ v + lowDeficitTQ (2 * v)
def D_mod01Q (v : ℕ) : ℚ := 2 * max (lowDeficitFQ v) (lowDeficitTQ (2 * v))
def D_mod2Q (v : ℕ) : ℚ :=
  max (max (4 * max (lowDeficitFQ v) (lowDeficitTQ (2 * v)))
           (3 * lowDeficitFQ v + lowDeficitTQ v))
      (max (2 * lowDeficitTQ (2 * v) + lowDeficitTQ v + lowDeficitFQ v)
           (4 * lowDeficitFQ v))

def regimeDeficitQ (k : ℕ) : ℕ → ℚ :=
  if k = 2 then D_avg2Q
  else if k = 4 then D_ov4Q
  else if k % 3 = 2 then D_mod2Q
  else D_mod01Q


private lemma D_ov4_le_mod01 (v : ℕ) : D_ov4Q v ≤ D_mod01Q v := by
  unfold D_ov4Q D_mod01Q
  have h1 := le_max_left (lowDeficitFQ v) (lowDeficitTQ (2 * v))
  have h2 := le_max_right (lowDeficitFQ v) (lowDeficitTQ (2 * v))
  linarith

private lemma fac_prod3 {a b c p : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (a * b * c).factorization p = a.factorization p + b.factorization p + c.factorization p := by
  rw [Nat.factorization_mul (mul_ne_zero ha hb) hc, Nat.factorization_mul ha hb]
  simp only [Finsupp.coe_add, Pi.add_apply]

private lemma fac_prod4 {a b c d p : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    (a * b * c * d).factorization p = a.factorization p + b.factorization p + c.factorization p + d.factorization p := by
  rw [Nat.factorization_mul (mul_ne_zero (mul_ne_zero ha hb) hc) hd]
  simp only [Finsupp.coe_add, Pi.add_apply]
  rw [fac_prod3 ha hb hc]

private lemma fac_prod5 {a b c d e p : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) :
    (a * b * c * d * e).factorization p =
      a.factorization p + b.factorization p + c.factorization p + d.factorization p + e.factorization p := by
  rw [Nat.factorization_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) hd) he]
  simp only [Finsupp.coe_add, Pi.add_apply]
  rw [fac_prod4 ha hb hc hd]

private lemma prod3_swap_bound {B p : ℕ} (hp : Nat.Prime p) (h3 : 3 < p) :
    let v := ((B + 1) * (B + 2) * (B + 3)).factorization p
    (blockDeficit ((B + 1) * (B + 3)) ((B + 2) ^ 2) true p : ℝ) ≤
      (max (lowDeficitFQ v) (lowDeficitTQ (2 * v)) : ℝ) := by
  intro v
  have hdvd_not_both : ¬ (p ∣ (B + 1) * (B + 3) ∧ p ∣ (B + 2) ^ 2) := by
    rintro ⟨h13, h2sq⟩
    have h2 := hp.dvd_of_dvd_pow h2sq
    rcases hp.dvd_mul.mp h13 with h1 | h3'
    · exact absurd (prod_consec_prime_unique hp h3 (by omega : 0 < 3) (by omega : 1 < 3) h1 h2) (by omega)
    · exact absurd (prod_consec_prime_unique hp h3 (by omega : 2 < 3) (by omega : 1 < 3) h3' h2) (by omega)
  unfold blockDeficit lowDeficitT lowDeficitF
  simp only [ite_true]
  by_cases h13 : p ∣ (B + 1) * (B + 3)
  · have h2nd : ¬ p ∣ (B + 2) ^ 2 := fun h => hdvd_not_both ⟨h13, h⟩
    have h2' : ¬ p ∣ (B + 2) := fun h => h2nd (dvd_pow h (by norm_num))
    have h2z : (B + 2).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd h2'
    have hv_eq : ((B + 1) * (B + 3)).factorization p = v := by
      dsimp [v]
      rw [Nat.factorization_mul (by positivity) (by positivity),
        fac_prod3 (by positivity) (by positivity) (by positivity), h2z]
      simp only [Finsupp.coe_add, Pi.add_apply]; omega
    rw [Nat.factorization_eq_zero_of_not_dvd h2nd, hv_eq]
    norm_num [lowDeficitTQ]
  · have h1nd : ¬ p ∣ B + 1 := fun h => h13 (dvd_mul_of_dvd_left h _)
    have h3nd : ¬ p ∣ B + 3 := fun h => h13 (dvd_mul_of_dvd_right h _)
    have h1z : (B + 1).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd h1nd
    have h3z : (B + 3).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd h3nd
    have hv_eq : ((B + 2) ^ 2).factorization p = 2 * v := by
      dsimp [v]
      rw [Nat.factorization_pow, fac_prod3 (by positivity) (by positivity) (by positivity), h1z, h3z]
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]; omega
    rw [Nat.factorization_eq_zero_of_not_dvd h13, hv_eq]
    norm_num [lowDeficitFQ]

private lemma blocks_prime_sum_le (B k p : ℕ) (hp : Nat.Prime p) (hpk : k < p) :
    (blocks B k).foldl (fun acc e => acc + (e.w : ℝ) * blockDeficit e.Q e.L e.swap p) 0 ≤
      (regimeDeficitQ k ((∏ i ∈ Finset.range k, (B + 1 + i)).factorization p) : ℝ) := by
  have haux : ∀ (B₀ k₀ : ℕ), k₀ ≤ k → 2 ≤ k₀ →
      (blocks B₀ k₀).foldl (fun acc e => acc + (e.w : ℝ) * blockDeficit e.Q e.L e.swap p) 0 ≤
        (regimeDeficitQ k₀ ((∏ i ∈ Finset.range k₀, (B₀ + 1 + i)).factorization p) : ℝ) := by
    intro B₀ k₀ hk₀ hk₀2
    induction k₀ using Nat.strong_induction_on generalizing B₀ with
    | h k₀ ih =>
      have hk₀p : k₀ < p := lt_of_le_of_lt hk₀ hpk
      match k₀ with
      | 0 | 1 => omega
      | 2 =>
        have hprod2 : (∏ i ∈ Finset.range 2, (B₀ + 1 + i)) = (B₀ + 1) * (B₀ + 2) := by
          simp [Finset.prod_range_succ, Nat.add_assoc]
        rw [hprod2]
        simp only [blocks, List.foldl_cons, List.foldl_nil, zero_add, Nat.cast_one, one_mul,
          regimeDeficitQ, ite_true]
        unfold D_avg2Q blockDeficit lowDeficitT lowDeficitF
        simp only [Bool.false_eq_true, ite_false, ite_true]
        have hnot : ¬ (p ∣ B₀ + 1 ∧ p ∣ B₀ + 2) := by
          rintro ⟨h1, h2⟩
          exact absurd (prod_consec_prime_unique hp hk₀p (by omega : 0 < 2) (by omega : 1 < 2) h1 h2) (by omega)
        by_cases h1 : p ∣ B₀ + 1
        · have h2 : ¬ p ∣ B₀ + 2 := fun h => hnot ⟨h1, h⟩
          have h2z : (B₀ + 2).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd h2
          rw [Nat.factorization_mul (by positivity) (by positivity)]
          simp only [Finsupp.coe_add, Pi.add_apply, h2z, add_zero, show lowDeficitTQ 0 = 0 from rfl, show lowDeficitFQ 0 = 0 from rfl]
          push_cast; linarith
        · have h1z : (B₀ + 1).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd h1
          rw [Nat.factorization_mul (by positivity) (by positivity)]
          simp only [Finsupp.coe_add, Pi.add_apply, h1z, zero_add, show lowDeficitTQ 0 = 0 from rfl, show lowDeficitFQ 0 = 0 from rfl]
          push_cast; linarith
      | 3 =>
        have hprod3 : (∏ i ∈ Finset.range 3, (B₀ + 1 + i)) = (B₀ + 1) * (B₀ + 2) * (B₀ + 3) := by
          simp [Finset.prod_range_succ, Nat.add_assoc]
        rw [hprod3]
        simp only [blocks, List.foldl_cons, List.foldl_nil, zero_add, Nat.cast_ofNat,
          regimeDeficitQ, show (3 : ℕ) ≠ 2 by omega, show (3 : ℕ) ≠ 4 by omega, ite_false, Nat.mod_self]
        unfold D_mod01Q
        have hb3 := prod3_swap_bound (B := B₀) hp hk₀p
        push_cast
        exact mul_le_mul_of_nonneg_left hb3 (by norm_num : (0 : ℝ) ≤ 2)
      | 4 =>
        have hprod4 : (∏ i ∈ Finset.range 4, (B₀ + 1 + i)) = (B₀ + 1) * (B₀ + 2) * (B₀ + 3) * (B₀ + 4) := by
          simp [Finset.prod_range_succ, Nat.add_assoc]
        rw [hprod4]
        simp only [blocks, List.foldl_cons, List.foldl_nil, zero_add, Nat.cast_one, one_mul,
          regimeDeficitQ, show (4 : ℕ) ≠ 2 by omega, ite_false, ite_true, D_ov4Q]
        let v := ((B₀ + 1) * (B₀ + 2) * (B₀ + 3) * (B₀ + 4)).factorization p
        have hv_fac : v = (B₀ + 1).factorization p + (B₀ + 2).factorization p +
            (B₀ + 3).factorization p + (B₀ + 4).factorization p :=
          fac_prod4 (by positivity) (by positivity) (by positivity) (by positivity)
        have hd : ∀ i < 4, p ∣ B₀ + 1 + i →
            ∀ j < 4, j ≠ i → ¬ p ∣ B₀ + 1 + j := by
          intro i hi hpi j hj hne hpj
          exact hne (prod_consec_prime_unique hp hk₀p hj hi hpj hpi)
        have hzero_block (Q L : ℕ) (hQ : ¬ p ∣ Q) (hL : ¬ p ∣ L) :
            blockDeficit Q L true p = 0 :=
          blockDeficit_zero true (Nat.factorization_eq_zero_of_not_dvd hQ) (Nat.factorization_eq_zero_of_not_dvd hL)
        by_cases h1 : p ∣ B₀ + 1
        · have h2 : ¬ p ∣ B₀ + 2 := by simpa [Nat.add_assoc] using hd 0 (by omega) h1 1 (by omega) (by omega)
          have h3 : ¬ p ∣ B₀ + 3 := by simpa [Nat.add_assoc] using hd 0 (by omega) h1 2 (by omega) (by omega)
          have h4 : ¬ p ∣ B₀ + 4 := by simpa [Nat.add_assoc] using hd 0 (by omega) h1 3 (by omega) (by omega)
          have hb2 : blockDeficit ((B₀ + 2) * (B₀ + 4)) ((B₀ + 3) ^ 2) true p = 0 :=
            hzero_block _ _ (hp.not_dvd_mul h2 h4) (fun h => h3 (hp.dvd_of_dvd_pow h))
          have hveq : ((B₀ + 1) * (B₀ + 3)).factorization p = v := by
            have h2z : (B₀ + 2).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd h2
            have h3z : (B₀ + 3).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd h3
            have h4z : (B₀ + 4).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd h4
            rw [hv_fac, Nat.factorization_mul (by positivity) (by positivity), h2z, h3z, h4z]
            simp only [Finsupp.coe_add, Pi.add_apply]; omega
          simp only [blockDeficit, lowDeficitT, lowDeficitF, ite_true] at hb2 ⊢
          rw [hb2, add_zero, Nat.factorization_eq_zero_of_not_dvd (fun h => h2 (hp.dvd_of_dvd_pow h)), hveq]
          simp only [show lowDeficitTQ 0 = 0 from rfl, Rat.cast_zero, add_zero]
          have hnn : (0 : ℝ) ≤ (lowDeficitTQ (2 * v) : ℝ) := by exact_mod_cast lowDeficitTQ_nonneg (2 * v)
          push_cast; linarith
        · by_cases h2 : p ∣ B₀ + 2
          · have h2' : p ∣ B₀ + 1 + 1 := by simpa [Nat.add_assoc] using h2
            have h3 : ¬ p ∣ B₀ + 3 := by simpa [Nat.add_assoc] using hd 1 (by omega) h2' 2 (by omega) (by omega)
            have h4 : ¬ p ∣ B₀ + 4 := by simpa [Nat.add_assoc] using hd 1 (by omega) h2' 3 (by omega) (by omega)
            have hveq : (B₀ + 2).factorization p = v := by
              have h1z : (B₀ + 1).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd h1
              have h3z : (B₀ + 3).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd h3
              have h4z : (B₀ + 4).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd h4
              rw [hv_fac, h1z, h3z, h4z]; omega
            simp only [blockDeficit, lowDeficitT, lowDeficitF, ite_true]
            rw [Nat.factorization_eq_zero_of_not_dvd (hp.not_dvd_mul h1 h3),
              Nat.factorization_eq_zero_of_not_dvd (fun h => h3 (hp.dvd_of_dvd_pow h)),
              Nat.factorization_pow, Nat.factorization_mul (by positivity) (by positivity)]
            simp only [Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
            rw [Nat.factorization_eq_zero_of_not_dvd h4, hveq]
            simp only [add_zero, show lowDeficitFQ 0 = 0 from rfl, show lowDeficitTQ 0 = 0 from rfl, Rat.cast_zero, zero_add]
            push_cast; linarith
          · by_cases h3 : p ∣ B₀ + 3
            · have h3' : p ∣ B₀ + 1 + 2 := by simpa [Nat.add_assoc] using h3
              have h4 : ¬ p ∣ B₀ + 4 := by simpa [Nat.add_assoc] using hd 2 (by omega) h3' 3 (by omega) (by omega)
              have hveq : (B₀ + 3).factorization p = v := by
                rw [hv_fac, Nat.factorization_eq_zero_of_not_dvd h1, Nat.factorization_eq_zero_of_not_dvd h2,
                  Nat.factorization_eq_zero_of_not_dvd h4]; omega
              simp only [blockDeficit, lowDeficitT, lowDeficitF, ite_true]
              rw [Nat.factorization_eq_zero_of_not_dvd (fun h => h2 (hp.dvd_of_dvd_pow h)),
                Nat.factorization_eq_zero_of_not_dvd (hp.not_dvd_mul h2 h4),
                Nat.factorization_pow, Nat.factorization_mul (by positivity) (by positivity)]
              simp only [Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
              rw [Nat.factorization_eq_zero_of_not_dvd h1, hveq]
              simp only [zero_add, show lowDeficitFQ 0 = 0 from rfl, show lowDeficitTQ 0 = 0 from rfl, Rat.cast_zero, add_zero]
              push_cast; linarith
            · by_cases h4 : p ∣ B₀ + 4
              · have hb1 : blockDeficit ((B₀ + 1) * (B₀ + 3)) ((B₀ + 2) ^ 2) true p = 0 :=
                  hzero_block _ _ (hp.not_dvd_mul h1 h3) (fun h => h2 (hp.dvd_of_dvd_pow h))
                have hveq : ((B₀ + 2) * (B₀ + 4)).factorization p = v := by
                  rw [hv_fac, Nat.factorization_mul (by positivity) (by positivity)]
                  simp only [Finsupp.coe_add, Pi.add_apply]
                  rw [Nat.factorization_eq_zero_of_not_dvd h1, Nat.factorization_eq_zero_of_not_dvd h2,
                    Nat.factorization_eq_zero_of_not_dvd h3]
                simp only [blockDeficit, lowDeficitT, lowDeficitF, ite_true] at hb1 ⊢
                rw [hb1, zero_add, Nat.factorization_eq_zero_of_not_dvd (fun h => h3 (hp.dvd_of_dvd_pow h)), hveq]
                simp only [show lowDeficitTQ 0 = 0 from rfl, Rat.cast_zero, add_zero]
                have hnn : (0 : ℝ) ≤ (lowDeficitTQ (2 * v) : ℝ) := by exact_mod_cast lowDeficitTQ_nonneg (2 * v)
                push_cast; linarith
              · have hb1 := hzero_block ((B₀ + 1) * (B₀ + 3)) ((B₀ + 2) ^ 2) (hp.not_dvd_mul h1 h3) (fun h => h2 (hp.dvd_of_dvd_pow h))
                have hb2 := hzero_block ((B₀ + 2) * (B₀ + 4)) ((B₀ + 3) ^ 2) (hp.not_dvd_mul h2 h4) (fun h => h3 (hp.dvd_of_dvd_pow h))
                rw [hb1, hb2, add_zero]
                exact_mod_cast add_nonneg (lowDeficitFQ_nonneg _) (lowDeficitTQ_nonneg _)
      | 5 =>
        have hprod5 : (∏ i ∈ Finset.range 5, (B₀ + 1 + i)) =
            (B₀ + 1) * (B₀ + 2) * (B₀ + 3) * (B₀ + 4) * (B₀ + 5) := by
          simp [Finset.prod_range_succ, Nat.add_assoc]
        rw [hprod5]
        simp only [blocks, List.foldl_cons, List.foldl_nil, zero_add, Nat.cast_one, one_mul, Nat.cast_ofNat,
          regimeDeficitQ, show (5 : ℕ) ≠ 2 by omega, show (5 : ℕ) ≠ 4 by omega, ite_false,
          show (5 : ℕ) % 3 = 2 by omega, ite_true, D_mod2Q]
        let v := ((B₀ + 1) * (B₀ + 2) * (B₀ + 3) * (B₀ + 4) * (B₀ + 5)).factorization p
        have hv_fac : v = (B₀ + 1).factorization p + (B₀ + 2).factorization p +
            (B₀ + 3).factorization p + (B₀ + 4).factorization p + (B₀ + 5).factorization p :=
          fac_prod5 (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        have hd : ∀ i < 5, p ∣ B₀ + 1 + i → ∀ j < 5, j ≠ i → ¬ p ∣ B₀ + 1 + j := by
          intro i hi hpi j hj hne hpj
          exact hne (prod_consec_prime_unique hp hk₀p hj hi hpj hpi)
        have hzero_block (Q L : ℕ) (sw : Bool) (hQ : ¬ p ∣ Q) (hL : ¬ p ∣ L) :
            blockDeficit Q L sw p = 0 :=
          blockDeficit_zero sw (Nat.factorization_eq_zero_of_not_dvd hQ) (Nat.factorization_eq_zero_of_not_dvd hL)
        have hd_max_nn : 0 ≤ (D_mod2Q v : ℝ) := by
          have : 0 ≤ 4 * lowDeficitFQ v := mul_nonneg (by norm_num) (lowDeficitFQ_nonneg v)
          exact_mod_cast this.trans (le_trans (le_max_right _ _) (le_max_right _ _))
        by_cases h1 : p ∣ B₀ + 1
        · have h2 : ¬ p ∣ B₀ + 2 := by simpa [Nat.add_assoc] using hd 0 (by omega) h1 1 (by omega) (by omega)
          have h3 : ¬ p ∣ B₀ + 3 := by simpa [Nat.add_assoc] using hd 0 (by omega) h1 2 (by omega) (by omega)
          have h4 : ¬ p ∣ B₀ + 4 := by simpa [Nat.add_assoc] using hd 0 (by omega) h1 3 (by omega) (by omega)
          have h5 : ¬ p ∣ B₀ + 5 := by simpa [Nat.add_assoc] using hd 0 (by omega) h1 4 (by omega) (by omega)
          have hb2 := hzero_block (B₀ + 4) (B₀ + 5) false h4 h5
          have hb3 := hzero_block (B₀ + 4) (B₀ + 5) true h4 h5
          have hb6 := hzero_block ((B₀ + 3) * (B₀ + 5)) ((B₀ + 4) ^ 2) true (hp.not_dvd_mul h3 h5) (fun h => h4 (hp.dvd_of_dvd_pow h))
          have hv1 : (B₀ + 1).factorization p = v := by
            rw [hv_fac, Nat.factorization_eq_zero_of_not_dvd h2, Nat.factorization_eq_zero_of_not_dvd h3,
              Nat.factorization_eq_zero_of_not_dvd h4, Nat.factorization_eq_zero_of_not_dvd h5]; omega
          simp only [blockDeficit, lowDeficitT, lowDeficitF, ite_true, Bool.false_eq_true, ite_false] at hb2 hb3 hb6 ⊢
          rw [hb2, hb3, hb6, Nat.factorization_eq_zero_of_not_dvd (fun h => h2 (hp.dvd_of_dvd_pow h)),
            Nat.factorization_eq_zero_of_not_dvd h2,
            Nat.factorization_mul (by positivity) (by positivity)]
          simp only [Finsupp.coe_add, Pi.add_apply]
          rw [Nat.factorization_eq_zero_of_not_dvd h3, hv1]
          simp only [add_zero, show lowDeficitTQ 0 = 0 from rfl, show lowDeficitFQ 0 = 0 from rfl, Rat.cast_zero, mul_zero, zero_add]
          have hle : (3 * lowDeficitFQ v + lowDeficitTQ v : ℚ) ≤ D_mod2Q v :=
            (le_max_right _ _).trans (le_max_left _ _)
          have hle' : ((3 * lowDeficitFQ v + lowDeficitTQ v : ℚ) : ℝ) ≤ (D_mod2Q v : ℝ) := by exact_mod_cast hle
          unfold D_mod2Q at hle'
          push_cast at hle' ⊢; linarith
        · by_cases h2 : p ∣ B₀ + 2
          · have h2' : p ∣ B₀ + 1 + 1 := by simpa [Nat.add_assoc] using h2
            have h3 : ¬ p ∣ B₀ + 3 := by simpa [Nat.add_assoc] using hd 1 (by omega) h2' 2 (by omega) (by omega)
            have h4 : ¬ p ∣ B₀ + 4 := by simpa [Nat.add_assoc] using hd 1 (by omega) h2' 3 (by omega) (by omega)
            have h5 : ¬ p ∣ B₀ + 5 := by simpa [Nat.add_assoc] using hd 1 (by omega) h2' 4 (by omega) (by omega)
            have hb2 := hzero_block (B₀ + 4) (B₀ + 5) false h4 h5
            have hb3 := hzero_block (B₀ + 4) (B₀ + 5) true h4 h5
            have hb6 := hzero_block ((B₀ + 3) * (B₀ + 5)) ((B₀ + 4) ^ 2) true (hp.not_dvd_mul h3 h5) (fun h => h4 (hp.dvd_of_dvd_pow h))
            have hv2 : (B₀ + 2).factorization p = v := by
              rw [hv_fac, Nat.factorization_eq_zero_of_not_dvd h1, Nat.factorization_eq_zero_of_not_dvd h3,
                Nat.factorization_eq_zero_of_not_dvd h4, Nat.factorization_eq_zero_of_not_dvd h5]; omega
            simp only [blockDeficit, lowDeficitT, lowDeficitF, ite_true, Bool.false_eq_true, ite_false] at hb2 hb3 hb6 ⊢
            rw [hb2, hb3, hb6, Nat.factorization_eq_zero_of_not_dvd (hp.not_dvd_mul h1 h3),
              Nat.factorization_eq_zero_of_not_dvd h1, Nat.factorization_pow]
            simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
            rw [hv2]
            simp only [show lowDeficitTQ 0 = 0 from rfl, show lowDeficitFQ 0 = 0 from rfl, Rat.cast_zero, mul_zero, zero_add, add_zero]
            have hle : (2 * lowDeficitTQ (2 * v) + lowDeficitTQ v + lowDeficitFQ v : ℚ) ≤ D_mod2Q v :=
              (le_max_left _ _).trans (le_max_right _ _)
            have hle' : ((2 * lowDeficitTQ (2 * v) + lowDeficitTQ v + lowDeficitFQ v : ℚ) : ℝ) ≤ (D_mod2Q v : ℝ) := by
              exact_mod_cast hle
            unfold D_mod2Q at hle'
            push_cast at hle' ⊢; linarith
          · by_cases h3 : p ∣ B₀ + 3
            · have h3' : p ∣ B₀ + 1 + 2 := by simpa [Nat.add_assoc] using h3
              have h4 : ¬ p ∣ B₀ + 4 := by simpa [Nat.add_assoc] using hd 2 (by omega) h3' 3 (by omega) (by omega)
              have h5 : ¬ p ∣ B₀ + 5 := by simpa [Nat.add_assoc] using hd 2 (by omega) h3' 4 (by omega) (by omega)
              have hb2 := hzero_block (B₀ + 4) (B₀ + 5) false h4 h5
              have hb3 := hzero_block (B₀ + 4) (B₀ + 5) true h4 h5
              have hb4 := hzero_block (B₀ + 1) (B₀ + 2) false h1 h2
              have hb5 := hzero_block (B₀ + 1) (B₀ + 2) true h1 h2
              have hv3 : (B₀ + 3).factorization p = v := by
                rw [hv_fac, Nat.factorization_eq_zero_of_not_dvd h1, Nat.factorization_eq_zero_of_not_dvd h2,
                  Nat.factorization_eq_zero_of_not_dvd h4, Nat.factorization_eq_zero_of_not_dvd h5]; omega
              simp only [blockDeficit, lowDeficitT, lowDeficitF, ite_true] at hb2 hb3 hb4 hb5 ⊢
              rw [hb2, hb3, hb4, hb5,
                Nat.factorization_eq_zero_of_not_dvd (fun h => h2 (hp.dvd_of_dvd_pow h)),
                Nat.factorization_eq_zero_of_not_dvd (fun h => h4 (hp.dvd_of_dvd_pow h)),
                Nat.factorization_mul (by positivity) (by positivity),
                Nat.factorization_mul (by positivity) (by positivity)]
              simp only [Finsupp.coe_add, Pi.add_apply]
              rw [Nat.factorization_eq_zero_of_not_dvd h1, Nat.factorization_eq_zero_of_not_dvd h5, hv3]
              simp only [zero_add, add_zero, show lowDeficitTQ 0 = 0 from rfl, Rat.cast_zero, mul_zero]
              have hle : (4 * lowDeficitFQ v : ℚ) ≤ D_mod2Q v :=
                (le_max_right _ _).trans (le_max_right _ _)
              have hle' : ((4 * lowDeficitFQ v : ℚ) : ℝ) ≤ (D_mod2Q v : ℝ) := by exact_mod_cast hle
              unfold D_mod2Q at hle'
              push_cast at hle' ⊢; linarith
            · by_cases h4 : p ∣ B₀ + 4
              · have h4' : p ∣ B₀ + 1 + 3 := by simpa [Nat.add_assoc] using h4
                have h5 : ¬ p ∣ B₀ + 5 := by simpa [Nat.add_assoc] using hd 3 (by omega) h4' 4 (by omega) (by omega)
                have hb1 := hzero_block ((B₀ + 1) * (B₀ + 3)) ((B₀ + 2) ^ 2) true (hp.not_dvd_mul h1 h3) (fun h => h2 (hp.dvd_of_dvd_pow h))
                have hb4 := hzero_block (B₀ + 1) (B₀ + 2) false h1 h2
                have hb5 := hzero_block (B₀ + 1) (B₀ + 2) true h1 h2
                have hv4 : (B₀ + 4).factorization p = v := by
                  rw [hv_fac, Nat.factorization_eq_zero_of_not_dvd h1, Nat.factorization_eq_zero_of_not_dvd h2,
                    Nat.factorization_eq_zero_of_not_dvd h3, Nat.factorization_eq_zero_of_not_dvd h5]; omega
                simp only [blockDeficit, lowDeficitT, lowDeficitF, ite_true, Bool.false_eq_true, ite_false] at hb1 hb4 hb5 ⊢
                rw [hb1, hb4, hb5, Nat.factorization_eq_zero_of_not_dvd h5,
                  Nat.factorization_eq_zero_of_not_dvd (hp.not_dvd_mul h3 h5),
                  Nat.factorization_pow]
                simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
                rw [hv4]
                simp only [show lowDeficitTQ 0 = 0 from rfl, show lowDeficitFQ 0 = 0 from rfl, Rat.cast_zero, mul_zero, zero_add, add_zero]
                have hle : (2 * lowDeficitTQ (2 * v) + lowDeficitTQ v + lowDeficitFQ v : ℚ) ≤ D_mod2Q v :=
                  (le_max_left _ _).trans (le_max_right _ _)
                have hle' : ((2 * lowDeficitTQ (2 * v) + lowDeficitTQ v + lowDeficitFQ v : ℚ) : ℝ) ≤ (D_mod2Q v : ℝ) := by
                  exact_mod_cast hle
                unfold D_mod2Q at hle'
                push_cast at hle' ⊢; linarith
              · by_cases h5 : p ∣ B₀ + 5
                · have hb1 := hzero_block ((B₀ + 1) * (B₀ + 3)) ((B₀ + 2) ^ 2) true (hp.not_dvd_mul h1 h3) (fun h => h2 (hp.dvd_of_dvd_pow h))
                  have hb4 := hzero_block (B₀ + 1) (B₀ + 2) false h1 h2
                  have hb5 := hzero_block (B₀ + 1) (B₀ + 2) true h1 h2
                  have hv5 : (B₀ + 5).factorization p = v := by
                    rw [hv_fac, Nat.factorization_eq_zero_of_not_dvd h1, Nat.factorization_eq_zero_of_not_dvd h2,
                      Nat.factorization_eq_zero_of_not_dvd h3, Nat.factorization_eq_zero_of_not_dvd h4]; omega
                  simp only [blockDeficit, lowDeficitT, lowDeficitF, ite_true, Bool.false_eq_true, ite_false] at hb1 hb4 hb5 ⊢
                  rw [hb1, hb4, hb5, Nat.factorization_eq_zero_of_not_dvd h4,
                    Nat.factorization_eq_zero_of_not_dvd (fun h => h4 (hp.dvd_of_dvd_pow h)),
                    Nat.factorization_mul (by positivity) (by positivity)]
                  simp only [Finsupp.coe_add, Pi.add_apply]
                  rw [Nat.factorization_eq_zero_of_not_dvd h3, hv5]
                  simp only [zero_add, show lowDeficitTQ 0 = 0 from rfl, show lowDeficitFQ 0 = 0 from rfl, Rat.cast_zero, mul_zero, add_zero]
                  have hle : (3 * lowDeficitFQ v + lowDeficitTQ v : ℚ) ≤ D_mod2Q v :=
                    (le_max_right _ _).trans (le_max_left _ _)
                  have hle' : ((3 * lowDeficitFQ v + lowDeficitTQ v : ℚ) : ℝ) ≤ (D_mod2Q v : ℝ) := by exact_mod_cast hle
                  unfold D_mod2Q at hle'
                  push_cast at hle' ⊢; linarith
                · have hb1 := hzero_block ((B₀ + 1) * (B₀ + 3)) ((B₀ + 2) ^ 2) true (hp.not_dvd_mul h1 h3) (fun h => h2 (hp.dvd_of_dvd_pow h))
                  have hb2 := hzero_block (B₀ + 4) (B₀ + 5) false h4 h5
                  have hb3 := hzero_block (B₀ + 4) (B₀ + 5) true h4 h5
                  have hb4 := hzero_block (B₀ + 1) (B₀ + 2) false h1 h2
                  have hb5 := hzero_block (B₀ + 1) (B₀ + 2) true h1 h2
                  have hb6 := hzero_block ((B₀ + 3) * (B₀ + 5)) ((B₀ + 4) ^ 2) true (hp.not_dvd_mul h3 h5) (fun h => h4 (hp.dvd_of_dvd_pow h))
                  rw [hb1, hb2, hb3, hb4, hb5, hb6]
                  unfold D_mod2Q at hd_max_nn
                  linarith
      | k' + 6 =>
        simp only [blocks, List.foldl_cons, zero_add]
        rw [foldl_add_const]
        have hsplit : ∏ i ∈ Finset.range (k' + 6), (B₀ + 1 + i) =
            (∏ i ∈ Finset.range 3, (B₀ + 1 + i)) * (∏ i ∈ Finset.range (k' + 3), (B₀ + 3 + 1 + i)) := by
          rw [show k' + 6 = 3 + (k' + 3) by omega, Finset.prod_range_add]
          congr 1; refine Finset.prod_congr rfl fun i _ => by omega
        rw [hsplit]
        by_cases hhead : p ∣ (B₀ + 1) * (B₀ + 3) * (B₀ + 2) ^ 2
        · have htail_ndvd : ∀ i ∈ Finset.range (k' + 3), ¬ p ∣ (B₀ + 3 + 1 + i) := by
            intro i hi hpi
            have hi' : i < k' + 3 := Finset.mem_range.mp hi
            have hpi' : p ∣ B₀ + 1 + (i + 3) := by convert hpi using 1; omega
            rcases hp.dvd_mul.mp hhead with h13 | h2sq
            · rcases hp.dvd_mul.mp h13 with h1 | h3
              · exact absurd (prod_consec_prime_unique hp hk₀p (by omega : 0 < k' + 6) (by omega : i + 3 < k' + 6) h1 hpi') (by omega)
              · exact absurd (prod_consec_prime_unique hp hk₀p (by omega : 2 < k' + 6) (by omega : i + 3 < k' + 6) h3 hpi') (by omega)
            · exact absurd (prod_consec_prime_unique hp hk₀p (by omega : 1 < k' + 6) (by omega : i + 3 < k' + 6) (hp.dvd_of_dvd_pow h2sq) hpi') (by omega)
          have htail_zero : ∀ e ∈ blocks (B₀ + 3) (k' + 3), (e.Q * e.L).factorization p = 0 := by
            intro e he
            have hdvd := blocks_dvd_prod_sq (B₀ + 3) (k' + 3) e he
            apply Nat.factorization_eq_zero_of_not_dvd
            intro hep
            have hprod_dvd : p ∣ ∏ i ∈ Finset.range (k' + 3), (B₀ + 3 + 1 + i) :=
              hp.dvd_of_dvd_pow (dvd_trans hep hdvd)
            obtain ⟨i, hi, hpi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hprod_dvd
            exact htail_ndvd i hi hpi
          have htail_zero : ∀ e ∈ blocks (B₀ + 3) (k' + 3), ¬ p ∣ e.Q * e.L := by
            intro e he hep
            have hdvd := blocks_dvd_prod_sq (B₀ + 3) (k' + 3) e he
            have hprod_dvd : p ∣ ∏ i ∈ Finset.range (k' + 3), (B₀ + 3 + 1 + i) :=
              hp.dvd_of_dvd_pow (dvd_trans hep hdvd)
            obtain ⟨i, hi, hpi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hprod_dvd
            exact htail_ndvd i hi hpi
          have hfold_zero : (blocks (B₀ + 3) (k' + 3)).foldl
              (fun acc e => acc + (e.w : ℝ) * blockDeficit e.Q e.L e.swap p) 0 = 0 := by
            have : ∀ l : List BlockEntry, (∀ e ∈ l, ¬ p ∣ e.Q * e.L) →
                l.foldl (fun acc e => acc + (e.w : ℝ) * blockDeficit e.Q e.L e.swap p) 0 = 0 := by
              intro l hl
              induction l with
              | nil => rfl
              | cons x xs ihl =>
                simp only [List.foldl_cons, zero_add]
                rw [foldl_add_const, ihl (fun q hq => hl q (by simp [hq]))]
                have hnd := hl x (by simp)
                have hQ : x.Q.factorization p = 0 :=
                  Nat.factorization_eq_zero_of_not_dvd (fun h => hnd (dvd_mul_of_dvd_left h _))
                have hL : x.L.factorization p = 0 :=
                  Nat.factorization_eq_zero_of_not_dvd (fun h => hnd (dvd_mul_of_dvd_right h _))
                rw [blockDeficit_zero x.swap hQ hL, mul_zero, add_zero]
            exact this _ htail_zero
          rw [hfold_zero, add_zero]
          have hprod_tail_ndvd : ¬ p ∣ ∏ i ∈ Finset.range (k' + 3), (B₀ + 3 + 1 + i) := by
            intro h
            obtain ⟨i, hi, hpi⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
            exact htail_ndvd i hi hpi
          rw [Nat.factorization_mul (Finset.prod_ne_zero_iff.mpr fun i _ => by omega)
            (Finset.prod_ne_zero_iff.mpr fun i _ => by omega)]
          simp only [Finsupp.coe_add, Pi.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hprod_tail_ndvd, add_zero]
          have hprod3 : (∏ i ∈ Finset.range 3, (B₀ + 1 + i)) = (B₀ + 1) * (B₀ + 2) * (B₀ + 3) := by
            simp [Finset.prod_range_succ, Nat.add_assoc]
          rw [hprod3]
          have h3p : 3 < p := lt_of_le_of_lt (by omega : 3 ≤ k' + 6) hk₀p
          have hb3 := prod3_swap_bound (B := B₀) hp h3p
          dsimp only at hb3
          simp only [regimeDeficitQ, show k' + 6 ≠ 2 by omega, show k' + 6 ≠ 4 by omega, ite_false]
          split_ifs with hmod
          · push_cast
            have hle : (4 * max (lowDeficitFQ (((B₀ + 1) * (B₀ + 2) * (B₀ + 3)).factorization p))
                (lowDeficitTQ (2 * ((B₀ + 1) * (B₀ + 2) * (B₀ + 3)).factorization p)) : ℚ) ≤
                D_mod2Q (((B₀ + 1) * (B₀ + 2) * (B₀ + 3)).factorization p) :=
              (le_max_left _ _).trans (le_max_left _ _)
            have hle' : ((4 * max (lowDeficitFQ (((B₀ + 1) * (B₀ + 2) * (B₀ + 3)).factorization p))
                (lowDeficitTQ (2 * ((B₀ + 1) * (B₀ + 2) * (B₀ + 3)).factorization p)) : ℚ) : ℝ) ≤
                (D_mod2Q (((B₀ + 1) * (B₀ + 2) * (B₀ + 3)).factorization p) : ℝ) := by exact_mod_cast hle
            push_cast at hle'
            linarith
          · unfold D_mod01Q; push_cast; linarith
        · have hQ : ¬ p ∣ (B₀ + 1) * (B₀ + 3) := fun h => hhead (dvd_mul_of_dvd_left h _)
          have hL : ¬ p ∣ (B₀ + 2) ^ 2 := fun h => hhead (dvd_mul_of_dvd_right h _)
          rw [blockDeficit_zero true (Nat.factorization_eq_zero_of_not_dvd hQ)
            (Nat.factorization_eq_zero_of_not_dvd hL), mul_zero, zero_add]
          have hhead_prod_ndvd : ¬ p ∣ ∏ i ∈ Finset.range 3, (B₀ + 1 + i) := by
            intro h
            simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at h
            apply hhead
            rcases hp.dvd_mul.mp h with h12 | h3
            · rcases hp.dvd_mul.mp h12 with h1 | h2
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 _) _
              · exact dvd_mul_of_dvd_right (dvd_pow h2 (by norm_num)) _
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3 _) _
          rw [Nat.factorization_mul (Finset.prod_ne_zero_iff.mpr fun i _ => by omega)
            (Finset.prod_ne_zero_iff.mpr fun i _ => by omega)]
          simp only [Finsupp.coe_add, Pi.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hhead_prod_ndvd, zero_add]
          have ih' := ih (k' + 3) (by omega) (B₀ + 3) (by omega) (by omega)
          refine ih'.trans ?_
          by_cases h4 : k' + 3 = 4
          · have h7 : k' + 6 = 7 := by omega
            simp only [regimeDeficitQ, h4, h7, show (4 : ℕ) ≠ 2 by omega, show (7 : ℕ) ≠ 2 by omega,
              show (7 : ℕ) ≠ 4 by omega, show (7 : ℕ) % 3 ≠ 2 by omega, ite_false, ite_true]
            exact_mod_cast D_ov4_le_mod01 ((∏ i ∈ Finset.range 4, (B₀ + 3 + 1 + i)).factorization p)
          · have hmod_eq : (k' + 6) % 3 = (k' + 3) % 3 := by omega
            simp only [regimeDeficitQ, show k' + 3 ≠ 2 by omega, show k' + 6 ≠ 2 by omega,
              show k' + 6 ≠ 4 by omega, h4, ite_false, hmod_eq, le_rfl]
  rcases lt_or_ge k 2 with hk2 | hk2
  · interval_cases k
    · simp only [blocks, List.foldl_nil, regimeDeficitQ, show (0 : ℕ) ≠ 2 by omega,
        show (0 : ℕ) ≠ 4 by omega, show (0 : ℕ) % 3 ≠ 2 by omega, ite_false, D_mod01Q]
      exact_mod_cast mul_nonneg (by norm_num) (le_trans (lowDeficitFQ_nonneg _) (le_max_left _ _))
    · simp only [blocks, List.foldl_nil, regimeDeficitQ, show (1 : ℕ) ≠ 2 by omega,
        show (1 : ℕ) ≠ 4 by omega, show (1 : ℕ) % 3 ≠ 2 by omega, ite_false, D_mod01Q]
      exact_mod_cast mul_nonneg (by norm_num) (le_trans (lowDeficitFQ_nonneg _) (le_max_left _ _))
  · exact haux B k le_rfl hk2

lemma sum_lowDeficit_blocks_le {A B k : ℕ} (hk : 2 ≤ k) (_hA : 1 ≤ A)
    (hEq : A.factorial = ∏ i ∈ Finset.range k, (B + 1 + i)) :
    blockPrimeSum B k ≤
      (∑ q ∈ A.factorial.primeFactors, (regimeDeficitQ k (A.factorial.factorization q) : ℝ) * Real.log q) +
        0.81718 * (sumW k : ℝ) * (Real.log 4 * k) := by
  let P := A.factorial.primeFactors
  have hsub_pf : ∀ e ∈ blocks B k, (e.Q * e.L).primeFactors ⊆ P := by
    intro e he p hp
    have hdvd := blocks_dvd_prod_sq B k e he
    rw [← hEq] at hdvd
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ A.factorial ^ 2 := (Nat.dvd_of_mem_primeFactors hp).trans hdvd
    exact Nat.mem_primeFactors.mpr ⟨hp_prime, hp_prime.dvd_of_dvd_pow hp_dvd, (Nat.factorial_pos A).ne'⟩
  have hterm : ∀ e ∈ blocks B k,
      (e.w : ℝ) * ∑ p ∈ (e.Q * e.L).primeFactors, blockDeficit e.Q e.L e.swap p * Real.log p ≤
      (e.w : ℝ) * ∑ p ∈ P, blockDeficit e.Q e.L e.swap p * Real.log p := by
    intro e he
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (hsub_pf e he) ?_) (by positivity)
    intro p hp _
    exact mul_nonneg (blockDeficit_nonneg _ _ _ _)
      (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le))
  have hfold_le : ∀ (l : List BlockEntry), (∀ e ∈ l, e ∈ blocks B k) →
      l.foldl (fun acc e => acc + (e.w : ℝ) * ∑ p ∈ ((e.Q * e.L).primeFactors : Finset ℕ),
        blockDeficit e.Q e.L e.swap p * Real.log (p : ℝ)) 0 ≤
      ∑ p ∈ P, l.foldl (fun acc e => acc + (e.w : ℝ) * blockDeficit e.Q e.L e.swap p) 0 * Real.log (p : ℝ) := by
    intro l hl
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, zero_add]
      rw [foldl_add_const]
      have hx := hterm x (hl x (by simp))
      have hxs := ih (fun q hq => hl q (by simp [hq]))
      have hmul_eq : (x.w : ℝ) * ∑ p ∈ P, blockDeficit x.Q x.L x.swap p * Real.log (p : ℝ) =
          ∑ p ∈ P, ((x.w : ℝ) * blockDeficit x.Q x.L x.swap p) * Real.log (p : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by ring
      have hswap : ∑ p ∈ P, ((x.w : ℝ) * blockDeficit x.Q x.L x.swap p) * Real.log (p : ℝ) +
          ∑ p ∈ P, xs.foldl (fun acc e => acc + (e.w : ℝ) * blockDeficit e.Q e.L e.swap p) 0 * Real.log (p : ℝ) =
          ∑ p ∈ P, xs.foldl (fun acc e => acc + (e.w : ℝ) * blockDeficit e.Q e.L e.swap p)
            ((x.w : ℝ) * blockDeficit x.Q x.L x.swap p) * Real.log (p : ℝ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [foldl_add_const (init := (x.w : ℝ) * blockDeficit x.Q x.L x.swap p)]; ring
      linarith
  have h1 := hfold_le (blocks B k) (fun _ h => h)
  change blockPrimeSum B k ≤ _ at h1
  refine h1.trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not P (fun p => p ≤ k)]
  have hD_nn : ∀ v, (0 : ℝ) ≤ (regimeDeficitQ k v : ℝ) := by
    intro v
    unfold regimeDeficitQ D_avg2Q D_ov4Q D_mod01Q D_mod2Q
    split_ifs
    · exact_mod_cast add_nonneg (lowDeficitTQ_nonneg v) (lowDeficitFQ_nonneg v)
    · exact_mod_cast add_nonneg (lowDeficitFQ_nonneg v) (lowDeficitTQ_nonneg (2 * v))
    · have : 0 ≤ 4 * lowDeficitFQ v := mul_nonneg (by norm_num) (lowDeficitFQ_nonneg v)
      exact_mod_cast this.trans (le_trans (le_max_right _ _) (le_max_right _ _))
    · exact_mod_cast mul_nonneg (by norm_num) ((lowDeficitFQ_nonneg v).trans (le_max_left _ _))
  have hhi : ∑ p ∈ P.filter (fun p => ¬ p ≤ k),
      (blocks B k).foldl (fun acc e => acc + (e.w : ℝ) * blockDeficit e.Q e.L e.swap p) 0 * Real.log p ≤
      ∑ p ∈ P, (regimeDeficitQ k (A.factorial.factorization p) : ℝ) * Real.log p := by
    refine le_trans (Finset.sum_le_sum fun p hp => ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun p hp _ =>
        mul_nonneg (hD_nn _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)))
    have hp_mem : p ∈ P := (Finset.mem_filter.mp hp).1
    have hp_gt : k < p := Nat.lt_of_not_le (Finset.mem_filter.mp hp).2
    have hp_pr := Nat.prime_of_mem_primeFactors hp_mem
    have hlog_nn : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp_pr.one_lt.le)
    rw [hEq]
    exact mul_le_mul_of_nonneg_right (blocks_prime_sum_le B k p hp_pr hp_gt) hlog_nn
  have hlo : ∑ p ∈ P.filter (fun p => p ≤ k),
      (blocks B k).foldl (fun acc e => acc + (e.w : ℝ) * blockDeficit e.Q e.L e.swap p) 0 * Real.log p ≤
      0.81718 * (sumW k : ℝ) * (Real.log 4 * k) := by
    have hvalid := blocks_valid B k
    have hfold_bound : ∀ (l : List BlockEntry), (∀ e ∈ l, 1 + e.Q = e.L) → ∀ (p : ℕ), Nat.Prime p →
        l.foldl (fun acc e => acc + (e.w : ℝ) * blockDeficit e.Q e.L e.swap p) 0 ≤
        0.81718 * l.foldl (fun acc e => acc + (e.w : ℝ)) 0 := by
      intro l hl p hp
      induction l with
      | nil => simp
      | cons x xs ih =>
        have hadd_w : xs.foldl (fun acc e => acc + (e.w : ℝ)) (x.w : ℝ) =
            (x.w : ℝ) + xs.foldl (fun acc e => acc + (e.w : ℝ)) 0 :=
          foldl_add_const xs (fun e => (e.w : ℝ)) (x.w : ℝ)
        simp only [List.foldl_cons, zero_add]
        rw [foldl_add_const, hadd_w]
        have hcop : Nat.Coprime x.Q x.L := by
          have := hl x (by simp)
          simpa [← this] using (Nat.coprime_add_self_right (n := x.Q) (m := 1)).mpr (by simp)
        have hx_le := mul_le_mul_of_nonneg_left (blockDeficit_le_max hcop x.swap hp) (by positivity : (0 : ℝ) ≤ x.w)
        have hxs := ih (fun e he => hl e (by simp [he]))
        linarith
    calc ∑ p ∈ P.filter (fun p => p ≤ k),
          (blocks B k).foldl (fun acc e => acc + (e.w : ℝ) * blockDeficit e.Q e.L e.swap p) 0 * Real.log p
        ≤ ∑ p ∈ P.filter (fun p => p ≤ k), (0.81718 * (sumW k : ℝ)) * Real.log p := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
          have hlog_nn : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp_pr.one_lt.le)
          have hfb := hfold_bound (blocks B k) (fun e he => (hvalid e he).1) p hp_pr
          rw [sumW_eq_foldl_real] at hfb
          exact mul_le_mul_of_nonneg_right hfb hlog_nn
      _ = 0.81718 * (sumW k : ℝ) * ∑ p ∈ P.filter (fun p => p ≤ k), Real.log p := by
          rw [← Finset.mul_sum]
      _ ≤ 0.81718 * (sumW k : ℝ) * Chebyshev.theta k := by
          gcongr
          rw [Chebyshev.theta_eq_sum_primesLE_log]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ =>
            Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le)
          intro p hp
          simp only [Finset.mem_filter] at hp
          exact Nat.mem_primesLE.mpr ⟨hp.2, Nat.prime_of_mem_primeFactors hp.1⟩
      _ ≤ 0.81718 * (sumW k : ℝ) * (Real.log 4 * k) := by
          gcongr
          exact Chebyshev.theta_le_log4_mul_x (by positivity)
  linarith

private lemma factorial_factorization_of_lt_sq {p : ℕ} (hp : Nat.Prime p) (A : ℕ) (hA : A < p ^ 2) :
    A.factorial.factorization p = A / p := by
  induction A with
  | zero => simp
  | succ n ih =>
    have hns : n < p ^ 2 := lt_of_le_of_lt (Nat.le_succ n) hA
    rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero n) (Nat.factorial_pos n).ne']
    simp only [Finsupp.coe_add, Pi.add_apply]
    rw [ih hns]
    by_cases hdvd : p ∣ n + 1
    · have hlt : ¬ p ^ 2 ∣ n + 1 := fun h => by
        have := Nat.le_of_dvd (Nat.succ_pos n) h; omega
      have hval1 : (n + 1).factorization p = 1 := by
        have hp_le : 0 < (n + 1).factorization p :=
          Nat.Prime.factorization_pos_of_dvd hp (Nat.succ_ne_zero n) hdvd
        have hp_lt : (n + 1).factorization p < 2 := by
          by_contra hge; push Not at hge
          exact hlt (dvd_trans (Nat.pow_dvd_pow p hge) (Nat.ordProj_dvd (n + 1) p))
        omega
      rw [hval1]
      obtain ⟨q, hq⟩ := hdvd
      have hdiv : (n + 1) / p = n / p + 1 := by
        rw [hq]
        have hq0 : 0 < q := by rcases Nat.eq_zero_or_pos q with rfl | hqpos; simp at hq; exact hqpos
        have hn_eq : n = p * (q - 1) + (p - 1) := by have := hp.pos; zify [hq0, this] at hq ⊢; linarith
        have hdiv_lhs : (p * q) / p = q := Nat.mul_div_cancel_left q hp.pos
        have hlt_p : p - 1 < p := Nat.sub_lt hp.pos Nat.zero_lt_one
        have hdiv_rhs : n / p = q - 1 := by rw [hn_eq, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hlt_p, add_zero]
        rw [hdiv_lhs, hdiv_rhs]; exact (Nat.sub_add_cancel hq0).symm
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hdvd, zero_add]
      symm; exact Nat.succ_div_of_not_dvd hdvd

private lemma theta_sub_theta_eq {a b : ℕ} (hab : b ≤ a) :
    Chebyshev.theta a - Chebyshev.theta b =
      ∑ p ∈ a.primesLE.filter (fun p => b < p), Real.log p := by
  have hsplit : a.primesLE = a.primesLE.filter (fun p => p ≤ b) ∪ a.primesLE.filter (fun p => b < p) := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, Nat.mem_primesLE]
    exact ⟨fun h => if hpb : p ≤ b then Or.inl ⟨h, hpb⟩ else Or.inr ⟨h, by omega⟩, fun h => h.elim And.left And.left⟩
  have hdisj : Disjoint (a.primesLE.filter (fun p => p ≤ b)) (a.primesLE.filter (fun p => b < p)) := by
    rw [Finset.disjoint_left]; intro p h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
  have heq_b : a.primesLE.filter (fun p => p ≤ b) = b.primesLE := by
    ext p; simp only [Finset.mem_filter, Nat.mem_primesLE]
    exact ⟨fun ⟨⟨_, hp⟩, hpb⟩ => ⟨hpb, hp⟩, fun ⟨hpb, hp⟩ => ⟨⟨hpb.trans hab, hp⟩, hpb⟩⟩
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log]
  nth_rw 1 [hsplit]
  rw [Finset.sum_union hdisj, heq_b]; ring

private lemma theta_le_div {A m : ℕ} (hA : 729 ≤ A) (hm1 : 1 ≤ m) (hm2 : m ≤ 27) :
    Chebyshev.theta (A / m : ℕ) ≤
      1.1056 * ((A : ℝ) / m) + 2 * (Real.log A) ^ 2 + 10 * Real.log A + 35 := by
  have hdiv_ge : 2 ≤ A / m := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  have hx2 : (2 : ℝ) ≤ ((A / m : ℕ) : ℝ) := by exact_mod_cast hdiv_ge
  have h1 := ChebyshevBound.theta_le_chebyshev ((A / m : ℕ) : ℝ) hx2
  have hfl : Nat.floor ((A / m : ℕ) : ℝ) = A / m := Nat.floor_natCast (A / m)
  rw [show (Chebyshev.theta (A / m : ℕ)) = Chebyshev.theta ((A / m : ℕ) : ℝ) from rfl]
  have h1' : Chebyshev.theta (A / m : ℕ) ≤ 1.1056 * ((A / m : ℕ) : ℝ) +
      2 * (Real.log ((A / m : ℕ) : ℝ)) ^ 2 + 10 * Real.log ((A / m : ℕ) : ℝ) + 35 := by
    simpa [Chebyshev.theta, hfl] using h1
  have hle_real : ((A / m : ℕ) : ℝ) ≤ (A : ℝ) / m := by
    rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self A m
  have hle_A : ((A / m : ℕ) : ℝ) ≤ A := hle_real.trans (div_le_self (by positivity) (by exact_mod_cast hm1))
  have hlog : Real.log ((A / m : ℕ) : ℝ) ≤ Real.log A := Real.log_le_log (by linarith) hle_A
  have hlog_nn : 0 ≤ Real.log ((A / m : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  have hlog_sq : (Real.log ((A / m : ℕ) : ℝ)) ^ 2 ≤ (Real.log A) ^ 2 := by nlinarith
  linarith

private lemma theta_ge_div {A m : ℕ} (hA : 729 ≤ A) (hm1 : 2 ≤ m) (hm2 : m ≤ 27) :
    0.9212 * ((A : ℝ) / m) - 0.785 * Real.sqrt A - 1.769 * ((A : ℝ) ^ ((1 : ℝ) / 3)) -
      0.81 * (Real.log A) ^ 2 - 14.4 * Real.log A - 116 ≤ Chebyshev.theta (A / m : ℕ) := by
  have hdiv_ge : 2 ≤ A / m := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  have hx2 : (2 : ℝ) ≤ ((A / m : ℕ) : ℝ) := by exact_mod_cast hdiv_ge
  have hfl : Nat.floor ((A / m : ℕ) : ℝ) = A / m := Nat.floor_natCast (A / m)
  have h1 := ChebyshevBound.theta_ge_chebyshev ((A / m : ℕ) : ℝ) hx2
  have h1' : 0.9212 * ((A / m : ℕ) : ℝ) - 1.1056 * Real.sqrt ((A / m : ℕ) : ℝ) -
      2.2112 * (((A / m : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) -
      0.81 * (Real.log ((A / m : ℕ) : ℝ)) ^ 2 - 14.4 * Real.log ((A / m : ℕ) : ℝ) - 115 ≤
      Chebyshev.theta (A / m : ℕ) := by
    simpa [Chebyshev.theta, hfl] using h1
  have hle_real : ((A / m : ℕ) : ℝ) ≤ (A : ℝ) / m := by
    rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self A m
  have hge_real : (A : ℝ) / m - 1 ≤ ((A / m : ℕ) : ℝ) := by
    have hlt : A < (A / m + 1) * m := by linarith [@Nat.lt_div_mul_add A m (by omega : 0 < m)]
    have hlt' : (A : ℝ) < ((A / m : ℕ) + 1 : ℝ) * m := by exact_mod_cast hlt
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith
  have hle_half : ((A / m : ℕ) : ℝ) ≤ (A : ℝ) / 2 :=
    hle_real.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by exact_mod_cast hm1))
  have hsqrt_le : Real.sqrt ((A / m : ℕ) : ℝ) ≤ 0.71 * Real.sqrt A := by
    calc Real.sqrt ((A / m : ℕ) : ℝ)
        ≤ Real.sqrt ((0.71 : ℝ) ^ 2 * A) := Real.sqrt_le_sqrt (by linarith)
      _ = 0.71 * Real.sqrt A := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hcbrt_le : ((A / m : ℕ) : ℝ) ^ ((1 : ℝ) / 3) ≤ 0.80 * ((A : ℝ) ^ ((1 : ℝ) / 3)) := by
    have hpow08 : (0.80 : ℝ) ^ (3 : ℕ) = 0.512 := by norm_num
    have hbase : ((A / m : ℕ) : ℝ) ≤ (0.80 : ℝ) ^ (3 : ℕ) * A := by rw [hpow08]; linarith
    calc ((A / m : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
        ≤ ((0.80 : ℝ) ^ (3 : ℕ) * A) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (by positivity) hbase (by norm_num)
      _ = ((0.80 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) * ((A : ℝ) ^ ((1 : ℝ) / 3)) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = 0.80 * ((A : ℝ) ^ ((1 : ℝ) / 3)) := by
          rw [← Real.rpow_natCast (0.80 : ℝ) 3, ← Real.rpow_mul (by norm_num)]; norm_num
  have hle_A : ((A / m : ℕ) : ℝ) ≤ A := hle_real.trans (div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ m)))
  have hlog : Real.log ((A / m : ℕ) : ℝ) ≤ Real.log A := Real.log_le_log (by linarith) hle_A
  have hlog_nn : 0 ≤ Real.log ((A / m : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  have hlog_sq : (Real.log ((A / m : ℕ) : ℝ)) ^ 2 ≤ (Real.log A) ^ 2 := by nlinarith
  have h092 : 0.9212 * ((A : ℝ) / m) - 0.9212 ≤ 0.9212 * ((A / m : ℕ) : ℝ) := by linarith only [hge_real]
  have hsq_nn : 0 ≤ Real.sqrt A := Real.sqrt_nonneg _
  have hcb_nn : 0 ≤ (A : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  have hsq : 1.1056 * Real.sqrt ((A / m : ℕ) : ℝ) ≤ 0.785 * Real.sqrt A := by
    linarith only [hsqrt_le, hsq_nn]
  have hcb : 2.2112 * (((A / m : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) ≤ 1.769 * ((A : ℝ) ^ ((1 : ℝ) / 3)) := by
    linarith only [hcbrt_le, hcb_nn]
  linarith only [h1', h092, hsq, hcb, hlog, hlog_sq]

def abelPosSumAux (D : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | 1 => D 1
  | m + 2 => abelPosSumAux D (m + 1) + max 0 (D (m + 2) - D (m + 1)) / (m + 2 : ℚ)

def abelNegSumAux (D : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | 1 => 0
  | m + 2 => abelNegSumAux D (m + 1) + min 0 (D (m + 2) - D (m + 1)) / (m + 2 : ℚ)

def abelPosErrAux (D : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | 1 => D 1
  | m + 2 => abelPosErrAux D (m + 1) + max 0 (D (m + 2) - D (m + 1))

def abelNegErrAux (D : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | 1 => 0
  | m + 2 => abelNegErrAux D (m + 1) + max 0 (D (m + 1) - D (m + 2))

private lemma abel_telescope (D : ℕ → ℚ) (A : ℕ) (h0 : D 27 = 0) :
    ∑ m ∈ Finset.Icc 1 26, (D m : ℝ) * (Chebyshev.theta (A / m : ℕ) - Chebyshev.theta (A / (m + 1) : ℕ)) =
      (D 1 : ℝ) * Chebyshev.theta A +
      ∑ m ∈ Finset.Icc 2 27, ((D m - D (m - 1) : ℚ) : ℝ) * Chebyshev.theta (A / m : ℕ) := by
  have hsplit : ∑ m ∈ Finset.Icc 1 26, (D m : ℝ) * (Chebyshev.theta (A / m : ℕ) - Chebyshev.theta (A / (m + 1) : ℕ)) =
      ∑ m ∈ Finset.Icc 1 26, (D m : ℝ) * Chebyshev.theta (A / m : ℕ) -
      ∑ m ∈ Finset.Icc 1 26, (D m : ℝ) * Chebyshev.theta (A / (m + 1) : ℕ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  have h1 : Finset.Icc 1 26 = insert 1 (Finset.Icc 2 26) := by decide
  have h2 : Finset.Icc 2 27 = insert 27 (Finset.Icc 2 26) := by decide
  have hshift : ∑ m ∈ Finset.Icc 1 26, (D m : ℝ) * Chebyshev.theta (A / (m + 1) : ℕ) =
      ∑ m ∈ Finset.Icc 2 27, (D (m - 1) : ℝ) * Chebyshev.theta (A / m : ℕ) := by
    refine Finset.sum_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
    · intro m₁ _ m₂ _ h; omega
    · intro m hm; simp only [Finset.mem_Icc] at hm; exact ⟨m - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m _; simp
  rw [hsplit, hshift]
  nth_rw 1 [h1]
  rw [Finset.sum_insert (by decide), Nat.div_one, h2]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide)]
  have hre : ∀ a b c d : ℝ, a + b - (c + d) = a + (-c + (b - d)) := fun _ _ _ _ => by ring
  rw [hre, ← Finset.sum_sub_distrib]
  simp only [Rat.cast_sub, Rat.cast_neg, h0, zero_sub]
  rw [show ∑ x ∈ Finset.Icc 2 26, ((D x : ℝ) * Chebyshev.theta (A / x : ℕ) - (D (x - 1) : ℝ) * Chebyshev.theta (A / x : ℕ)) =
      ∑ x ∈ Finset.Icc 2 26, ((D x : ℝ) - D (x - 1)) * Chebyshev.theta (A / x : ℕ) from
    Finset.sum_congr rfl fun m _ => by ring]
  ring

private lemma abel_Icc2_sum_le (D : ℕ → ℚ) (A : ℕ) (hA : 729 ≤ A) :
    ∑ m ∈ Finset.Icc 2 27, ((D m - D (m - 1) : ℚ) : ℝ) * Chebyshev.theta (A / m : ℕ) ≤
      (1.1056 * ((abelPosSumAux D 27 - D 1 : ℚ) : ℝ) + 0.9212 * ((abelNegSumAux D 27 : ℚ) : ℝ)) * (A : ℝ) +
      0.785 * ((abelNegErrAux D 27 : ℚ) : ℝ) * Real.sqrt A +
      1.769 * ((abelNegErrAux D 27 : ℚ) : ℝ) * ((A : ℝ) ^ ((1 : ℝ) / 3)) +
      (2 * ((abelPosErrAux D 27 - D 1 : ℚ) : ℝ) + 0.81 * ((abelNegErrAux D 27 : ℚ) : ℝ)) * (Real.log A) ^ 2 +
      (10 * ((abelPosErrAux D 27 - D 1 : ℚ) : ℝ) + 14.4 * ((abelNegErrAux D 27 : ℚ) : ℝ)) * Real.log A +
      (35 * ((abelPosErrAux D 27 - D 1 : ℚ) : ℝ) + 116 * ((abelNegErrAux D 27 : ℚ) : ℝ)) := by
  have haux : ∀ n : ℕ, 1 ≤ n → n ≤ 27 →
      ∑ m ∈ Finset.Icc 2 n, ((D m - D (m - 1) : ℚ) : ℝ) * Chebyshev.theta (A / m : ℕ) ≤
        (1.1056 * ((abelPosSumAux D n - D 1 : ℚ) : ℝ) + 0.9212 * ((abelNegSumAux D n : ℚ) : ℝ)) * (A : ℝ) +
        0.785 * ((abelNegErrAux D n : ℚ) : ℝ) * Real.sqrt A +
        1.769 * ((abelNegErrAux D n : ℚ) : ℝ) * ((A : ℝ) ^ ((1 : ℝ) / 3)) +
        (2 * ((abelPosErrAux D n - D 1 : ℚ) : ℝ) + 0.81 * ((abelNegErrAux D n : ℚ) : ℝ)) * (Real.log A) ^ 2 +
        (10 * ((abelPosErrAux D n - D 1 : ℚ) : ℝ) + 14.4 * ((abelNegErrAux D n : ℚ) : ℝ)) * Real.log A +
        (35 * ((abelPosErrAux D n - D 1 : ℚ) : ℝ) + 116 * ((abelNegErrAux D n : ℚ) : ℝ)) := by
    intro n hn1 hn27
    induction n with
    | zero => omega
    | succ k ih =>
      rcases k with _ | m
      · have hIcc : Finset.Icc 2 1 = ∅ := by decide
        rw [hIcc, Finset.sum_empty]
        simp [abelPosSumAux, abelNegSumAux, abelPosErrAux, abelNegErrAux]
      · have hm2 : 2 ≤ m + 2 := by omega
        have hsplit : Finset.Icc 2 (m + 2) = insert (m + 2) (Finset.Icc 2 (m + 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : m + 2 ∉ Finset.Icc 2 (m + 1) := by simp
        rw [hsplit, Finset.sum_insert hnotmem]
        have ih' := ih (by omega) (by omega)
        have hup := theta_le_div hA (by omega : 1 ≤ m + 2) (by omega : m + 2 ≤ 27)
        have hlo := theta_ge_div hA hm2 (by omega : m + 2 ≤ 27)
        set d : ℚ := D (m + 2) - D (m + 1)
        have hterm : ((d : ℚ) : ℝ) * Chebyshev.theta (A / (m + 2) : ℕ) ≤
            ((max 0 d : ℚ) : ℝ) * (1.1056 * ((A : ℝ) / ((m + 2 : ℕ) : ℝ)) + 2 * (Real.log A) ^ 2 + 10 * Real.log A + 35) +
            ((min 0 d : ℚ) : ℝ) * (0.9212 * ((A : ℝ) / ((m + 2 : ℕ) : ℝ)) - 0.785 * Real.sqrt A - 1.769 * ((A : ℝ) ^ ((1 : ℝ) / 3)) -
              0.81 * (Real.log A) ^ 2 - 14.4 * Real.log A - 116) := by
          by_cases hd : 0 ≤ d
          · have hd0 : (0 : ℝ) ≤ (d : ℝ) := Rat.cast_nonneg.mpr hd
            have hmax : max 0 d = d := max_eq_right hd
            have hmin : min 0 d = 0 := min_eq_left hd
            rw [hmax, hmin, Rat.cast_zero, zero_mul, add_zero]
            exact mul_le_mul_of_nonneg_left hup hd0
          · push Not at hd
            have hd0 : (d : ℝ) ≤ 0 := Rat.cast_nonpos.mpr hd.le
            have hmax : max 0 d = 0 := max_eq_left hd.le
            have hmin : min 0 d = d := min_eq_right hd.le
            rw [hmax, hmin, Rat.cast_zero, zero_mul, zero_add]
            exact mul_le_mul_of_nonpos_left hlo hd0
        have hmin_eq : -min 0 d = max 0 (D (m + 1) - D (m + 2)) := by
          dsimp [d]; by_cases hd : 0 ≤ D (m + 2) - D (m + 1)
          · rw [min_eq_left hd, neg_zero, max_eq_left (by linarith)]
          · rw [min_eq_right (le_of_not_ge hd), max_eq_right (by linarith)]; ring
        have hmin_r : ((max 0 (D (m + 1) - D (m + 2)) : ℚ) : ℝ) = -((min 0 d : ℚ) : ℝ) := by
          exact_mod_cast hmin_eq.symm
        simp only [abelPosSumAux, abelNegSumAux, abelPosErrAux, abelNegErrAux] at ih' ⊢
        dsimp only [d] at hterm
        push_cast at ih' hterm ⊢
        rw [show max (0 : ℝ) ((D (m + 1) : ℝ) - D (m + 2)) = -min (0 : ℝ) ((D (m + 2) : ℝ) - D (m + 1)) from by
          exact_mod_cast hmin_eq.symm]
        exact (add_le_add hterm ih').trans_eq (by ring)
  exact haux 27 (by omega) le_rfl

lemma sum_abel_factorial_le (D : ℕ → ℚ) (hnn : ∀ v, 0 ≤ D v)
    (hzero : ∀ v, 27 ≤ v → D v = 0) (Dmax : ℚ) (hmax : ∀ v, D v ≤ Dmax)
    {A : ℕ} (hA : 729 ≤ A) :
    (∑ p ∈ A.factorial.primeFactors, (D (A.factorial.factorization p) : ℝ) * Real.log p) ≤
      (1.1056 * (abelPosSumAux D 27 : ℝ) + 0.9212 * (abelNegSumAux D 27 : ℝ)) * (A : ℝ) +
      (1.387 * (Dmax : ℝ) + 0.785 * (abelNegErrAux D 27 : ℝ)) * Real.sqrt A +
      (1.769 * (abelNegErrAux D 27 : ℚ) : ℝ) * ((A : ℝ) ^ ((1 : ℝ) / 3)) +
      (2 * (abelPosErrAux D 27 : ℝ) + 0.81 * (abelNegErrAux D 27 : ℝ)) * (Real.log A) ^ 2 +
      (10 * (abelPosErrAux D 27 : ℝ) + 14.4 * (abelNegErrAux D 27 : ℝ)) * Real.log A +
      (35 * (abelPosErrAux D 27 : ℝ) + 116 * (abelNegErrAux D 27 : ℝ)) := by
  let P := A.factorial.primeFactors
  have hP_le : ∀ p ∈ P, p ≤ A := fun p hp =>
    (Nat.Prime.dvd_factorial (Nat.prime_of_mem_primeFactors hp)).mp (Nat.dvd_of_mem_primeFactors hp)
  rw [← Finset.sum_filter_add_sum_filter_not P (fun p => p ≤ Nat.sqrt A)]
  have hsqrt_part : ∑ p ∈ P.filter (fun p => p ≤ Nat.sqrt A),
      (D (A.factorial.factorization p) : ℝ) * Real.log p ≤
      (Dmax : ℝ) * (1.387 * Real.sqrt A) := by
    have hDmax_nn : (0 : ℝ) ≤ Dmax := by exact_mod_cast (hnn 0).trans (hmax 0)
    have h1 : ∑ p ∈ P.filter (fun p => p ≤ Nat.sqrt A),
        (D (A.factorial.factorization p) : ℝ) * Real.log p ≤
        ∑ p ∈ P.filter (fun p => p ≤ Nat.sqrt A), (Dmax : ℝ) * Real.log p := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hlog_nn : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp_pr.one_lt.le)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmax _) hlog_nn
    rw [← Finset.mul_sum] at h1
    have h2 : ∑ p ∈ P.filter (fun p => p ≤ Nat.sqrt A), Real.log p ≤ Chebyshev.theta (Nat.sqrt A) := by
      rw [Chebyshev.theta_eq_sum_primesLE_log]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le)
      intro p hp
      simp only [Finset.mem_filter, Nat.mem_primesLE] at hp ⊢
      exact ⟨hp.2, Nat.prime_of_mem_primeFactors hp.1⟩
    have h3 : Chebyshev.theta (Nat.sqrt A) ≤ Real.log 4 * (Nat.sqrt A : ℝ) :=
      Chebyshev.theta_le_log4_mul_x (by positivity)
    have hsqrt_le : (Nat.sqrt A : ℝ) ≤ Real.sqrt A := by
      rw [Real.le_sqrt' (by positivity)]
      exact_mod_cast (by rw [sq]; exact Nat.sqrt_le A : (Nat.sqrt A) ^ 2 ≤ A)
    have hlog4 : Real.log 4 < 1.387 := by
      have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]; linarith [Real.log_two_lt_d9]
    have h4 : Real.log 4 * (Nat.sqrt A : ℝ) ≤ 1.387 * Real.sqrt A :=
      mul_le_mul hlog4.le hsqrt_le (by positivity) (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans (h3.trans h4)) hDmax_nn)
  have hgt_part : ∑ p ∈ P.filter (fun p => ¬ p ≤ Nat.sqrt A),
      (D (A.factorial.factorization p) : ℝ) * Real.log p ≤
      ∑ m ∈ Finset.Icc 1 26, (D m : ℝ) * (Chebyshev.theta (A / m : ℕ) - Chebyshev.theta (A / (m + 1) : ℕ)) := by
    have hgt_eq : ∑ p ∈ P.filter (fun p => ¬ p ≤ Nat.sqrt A),
        (D (A.factorial.factorization p) : ℝ) * Real.log p =
        ∑ p ∈ (P.filter (fun p => ¬ p ≤ Nat.sqrt A)).filter (fun p => A / p ∈ Finset.Icc 1 26),
          (D (A / p) : ℝ) * Real.log p := by
      rw [← Finset.sum_filter_add_sum_filter_not (P.filter (fun p => ¬ p ≤ Nat.sqrt A)) (fun p => A / p ∈ Finset.Icc 1 26)]
      have hzero_sum : ∑ p ∈ (P.filter (fun p => ¬ p ≤ Nat.sqrt A)).filter (fun p => ¬ A / p ∈ Finset.Icc 1 26),
          (D (A.factorial.factorization p) : ℝ) * Real.log p = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        simp only [Finset.mem_filter, Finset.mem_Icc, not_and, not_le] at hp
        have hp_lt_sq : A < p ^ 2 := (Nat.sqrt_lt').mp (by omega : Nat.sqrt A < p)
        have hp_pr := Nat.prime_of_mem_primeFactors hp.1.1
        have hp_le := hP_le p hp.1.1
        have hdiv1 : 1 ≤ A / p := Nat.div_pos hp_le hp_pr.pos
        have hdiv27 : 27 ≤ A / p := by omega
        rw [factorial_factorization_of_lt_sq hp_pr A hp_lt_sq, hzero _ hdiv27, Rat.cast_zero, zero_mul]
      rw [hzero_sum, add_zero]
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [Finset.mem_filter] at hp
      have hp_lt_sq : A < p ^ 2 := (Nat.sqrt_lt').mp (by omega : Nat.sqrt A < p)
      rw [factorial_factorization_of_lt_sq (Nat.prime_of_mem_primeFactors hp.1.1) A hp_lt_sq]
    rw [hgt_eq, ← Finset.sum_fiberwise_of_maps_to (g := fun p => A / p) (t := Finset.Icc 1 26)
      (fun p hp => (Finset.mem_filter.mp hp).2)]
    refine Finset.sum_le_sum fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    have hcongr : ∑ x ∈ ((P.filter (fun p => ¬ p ≤ Nat.sqrt A)).filter (fun p => A / p ∈ Finset.Icc 1 26)).filter
        (fun p => A / p = m), (D (A / x) : ℝ) * Real.log x =
        (D m : ℝ) * ∑ x ∈ ((P.filter (fun p => ¬ p ≤ Nat.sqrt A)).filter (fun p => A / p ∈ Finset.Icc 1 26)).filter
        (fun p => A / p = m), Real.log x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx => ?_; rw [(Finset.mem_filter.mp hx).2]
    rw [hcongr]
    refine mul_le_mul_of_nonneg_left ?_ (by exact_mod_cast hnn m)
    rw [theta_sub_theta_eq (Nat.div_le_div_left (by omega) (by omega))]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2.one_lt.le)
    intro p hp
    simp only [Finset.mem_filter, Nat.mem_primesLE] at hp ⊢
    have hp_pr := Nat.prime_of_mem_primeFactors hp.1.1.1
    have hdiv_eq : A / p = m := hp.2
    have hm_le : p ≤ A / m := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm, ← hdiv_eq]; exact Nat.div_mul_le_self A p)
    have hm_gt : A / (m + 1) < p := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      have hlt : A < (A / p + 1) * p := by linarith [@Nat.lt_div_mul_add A p hp_pr.pos]
      rw [hdiv_eq] at hlt; linarith
    exact ⟨⟨hm_le, hp_pr⟩, hm_gt⟩
  have htel := abel_telescope D A (hzero 27 le_rfl)
  have hIcc := abel_Icc2_sum_le D A hA
  have hθA := theta_le_div hA le_rfl (by norm_num : 1 ≤ 27)
  rw [Nat.div_one] at hθA
  have hθA_mul := mul_le_mul_of_nonneg_left hθA (by exact_mod_cast hnn 1 : (0 : ℝ) ≤ (D 1 : ℝ))
  simp only [Nat.cast_one, div_one] at hθA_mul
  push_cast at htel hIcc hθA_mul ⊢
  linarith

private lemma blocks_ineq_sum (l : List BlockEntry)
    (hvalid : ∀ e ∈ l, 1 + e.Q = e.L ∧ 0 < e.Q ∧ 0 < e.L)
    (hblocks : ∀ e ∈ l,
      (if e.swap then (0.14899 : ℝ) else 0.31718) * Real.log e.Q
        + (if e.swap then (0.31718 : ℝ) else 0.14899) * Real.log e.L
        - ∑ p ∈ ((e.Q * e.L).primeFactors : Finset ℕ), blockDeficit e.Q e.L e.swap p * Real.log (p : ℝ)
        ≤ max (Real.log e.L / 3) 8.8 + 7) :
    0.13283 * l.foldl (fun acc e => acc + (e.w : ℝ) * Real.log e.Q) 0 ≤
      l.foldl (fun acc e => acc + (e.w : ℝ) * ∑ p ∈ ((e.Q * e.L).primeFactors : Finset ℕ),
        blockDeficit e.Q e.L e.swap p * Real.log (p : ℝ)) 0 +
      16.0 * l.foldl (fun acc e => acc + (e.w : ℝ)) 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx_v := hvalid x (by simp)
    have hx_b := hblocks x (by simp)
    have hxs := ih (fun q hq => hvalid q (by simp [hq])) (fun q hq => hblocks q (by simp [hq]))
    have fold_add_log (init : ℝ) :
        xs.foldl (fun acc e => acc + (e.w : ℝ) * Real.log e.Q) init =
          init + xs.foldl (fun acc e => acc + (e.w : ℝ) * Real.log e.Q) 0 :=
      foldl_add_const xs (fun e => (e.w : ℝ) * Real.log e.Q) init
    have fold_add_ps (init : ℝ) :
        xs.foldl (fun acc e => acc + (e.w : ℝ) * ∑ p ∈ ((e.Q * e.L).primeFactors : Finset ℕ),
          blockDeficit e.Q e.L e.swap p * Real.log (p : ℝ)) init =
          init + xs.foldl (fun acc e => acc + (e.w : ℝ) * ∑ p ∈ ((e.Q * e.L).primeFactors : Finset ℕ),
            blockDeficit e.Q e.L e.swap p * Real.log (p : ℝ)) 0 :=
      foldl_add_const xs _ init
    have fold_add_w (init : ℝ) :
        xs.foldl (fun acc e => acc + (e.w : ℝ)) init =
          init + xs.foldl (fun acc e => acc + (e.w : ℝ)) 0 :=
      foldl_add_const xs (fun e => (e.w : ℝ)) init
    simp only [List.foldl_cons, zero_add]
    rw [fold_add_log, fold_add_ps, fold_add_w]
    have hx1_pos : (0 : ℝ) < x.Q := by exact_mod_cast hx_v.2.1
    have hx1_ge1 : (1 : ℝ) ≤ x.Q := by exact_mod_cast hx_v.2.1
    have hx2_pos : (0 : ℝ) < x.L := by exact_mod_cast hx_v.2.2
    have hx2_ge1 : (1 : ℝ) ≤ x.L := by exact_mod_cast hx_v.2.2
    have hlog_x2_nn : 0 ≤ Real.log x.L := Real.log_nonneg hx2_ge1
    have hlog_diff : Real.log x.L - Real.log x.Q ≤ 1 := by
      have hdiv_pos : (0 : ℝ) < (x.L : ℝ) / x.Q := div_pos hx2_pos hx1_pos
      rw [← Real.log_div hx2_pos.ne' hx1_pos.ne']
      have hle : (x.L : ℝ) / x.Q ≤ 2 := by
        rw [div_le_iff₀ hx1_pos]
        have hx2_eq : (x.L : ℝ) = (x.Q : ℝ) + 1 := by exact_mod_cast (by omega : x.L = x.Q + 1)
        linarith only [hx1_ge1, hx2_eq]
      linarith [Real.log_le_sub_one_of_pos hdiv_pos]
    have hmax : max (Real.log x.L / 3) 8.8 ≤ Real.log x.L / 3 + 8.8 := by
      apply max_le <;> linarith
    have hx_single : 0.13283 * Real.log x.Q ≤
        (∑ p ∈ ((x.Q * x.L).primeFactors : Finset ℕ), blockDeficit x.Q x.L x.swap p * Real.log (p : ℝ)) + 16.0 := by
      cases hs : x.swap <;> simp only [hs, Bool.false_eq_true, ite_false, ite_true] at hx_b ⊢ <;> linarith
    have hx_mul := mul_le_mul_of_nonneg_left hx_single (by positivity : (0 : ℝ) ≤ x.w)
    push_cast
    linarith

private lemma cbrt_le_sqrt_div_four {A : ℕ} (hA : 4096 ≤ A) :
    (A : ℝ) ^ ((1 : ℝ) / 3) ≤ Real.sqrt A / 4 := by
  have hA4096 : (4096 : ℝ) ≤ A := by exact_mod_cast hA
  have hApos : (0 : ℝ) < A := by linarith
  have hA6 : (4 : ℝ) ^ (6 : ℕ) ≤ A := by
    calc (4 : ℝ) ^ (6 : ℕ) = (4096 : ℝ) := by norm_num
      _ ≤ A := hA4096
  have hpow : (4 : ℝ) ≤ (A : ℝ) ^ ((1 : ℝ) / 6) := by
    calc (4 : ℝ) = ((4 : ℝ) ^ (6 : ℕ)) ^ ((1 : ℝ) / 6) := by
          rw [← Real.rpow_natCast (4 : ℝ) 6, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (A : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_le_rpow (by positivity) hA6 (by norm_num)
  have hmul : 4 * ((A : ℝ) ^ ((1 : ℝ) / 3)) ≤ (A : ℝ) ^ ((1 : ℝ) / 6) * ((A : ℝ) ^ ((1 : ℝ) / 3)) :=
    mul_le_mul_of_nonneg_right hpow (by positivity)
  have hrhs : (A : ℝ) ^ ((1 : ℝ) / 6) * ((A : ℝ) ^ ((1 : ℝ) / 3)) = Real.sqrt A := by
    rw [← Real.rpow_add hApos, Real.sqrt_eq_rpow]; norm_num
  linarith

private lemma log_le_sqrt_quarter (A : ℕ) (hA : 1 ≤ A) :
    Real.log A ≤ 4 * Real.sqrt (Real.sqrt A) / 15 + 7.1 := by
  set y := Real.sqrt (Real.sqrt A)
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hy_pos : 0 < y := by dsimp [y]; positivity
  have hlogA : Real.log A = 4 * Real.log y := by
    have hs1 : 0 < Real.sqrt A := Real.sqrt_pos.mpr (by linarith)
    calc Real.log A = Real.log (Real.sqrt A * Real.sqrt A) := by rw [Real.mul_self_sqrt (by linarith)]
      _ = 2 * Real.log (Real.sqrt A) := by rw [Real.log_mul hs1.ne' hs1.ne']; ring
      _ = 2 * Real.log (y * y) := by rw [Real.mul_self_sqrt (by positivity)]
      _ = 4 * Real.log y := by rw [Real.log_mul hy_pos.ne' hy_pos.ne']; ring
  have hy15 : Real.log (y / 15) ≤ y / 15 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hy_pos.ne' (by norm_num)] at hy15
  have hlog15 : Real.log 15 < 4 * Real.log 2 := by
    have hlt : (15 : ℝ) < 2 ^ (4 : ℕ) := by norm_num
    have := Real.log_lt_log (by norm_num) hlt
    simpa [Real.log_pow] using this
  have hlog2 : Real.log 2 < 0.6932 := by linarith [Real.log_two_lt_d9]
  linarith

private lemma abelNegErrAux_nonneg (D : ℕ → ℚ) : ∀ n, 0 ≤ abelNegErrAux D n
  | 0 => le_rfl
  | 1 => le_rfl
  | m + 2 => add_nonneg (abelNegErrAux_nonneg D (m + 1)) (le_max_left _ _)

private lemma lowDeficitFQ_le_of_ge2 {v : ℕ} (hv : 2 ≤ v) : lowDeficitFQ v ≤ 0.4033 := by
  unfold lowDeficitFQ; split <;> first | omega | norm_num

private lemma lowDeficitTQ_le_of_ge4 {v : ℕ} (hv : 4 ≤ v) : lowDeficitTQ v ≤ 0.3687 := by
  unfold lowDeficitTQ; split <;> first | omega | norm_num

private lemma abel_avg2_eval :
    abelPosSumAux D_avg2Q 27 ≤ 1.46676 ∧ abelNegSumAux D_avg2Q 27 ≤ -0.42112 ∧
    abelPosErrAux D_avg2Q 27 ≤ 1.4680 ∧ abelNegErrAux D_avg2Q 27 ≤ 1.4680 ∧
    ∀ v, D_avg2Q v ≤ 1.4662 := by
  refine ⟨?_, ?_, ?_, ?_, fun v => ?_⟩
  · norm_num [abelPosSumAux, D_avg2Q, lowDeficitTQ, lowDeficitFQ]
  · norm_num [abelNegSumAux, D_avg2Q, lowDeficitTQ, lowDeficitFQ]
  · norm_num [abelPosErrAux, D_avg2Q, lowDeficitTQ, lowDeficitFQ]
  · norm_num [abelNegErrAux, D_avg2Q, lowDeficitTQ, lowDeficitFQ]
  · unfold D_avg2Q; linarith [lowDeficitTQ_le v, lowDeficitFQ_le v]

private lemma abel_ov4_eval :
    abelPosSumAux D_ov4Q 27 ≤ 1.28336 ∧ abelNegSumAux D_ov4Q 27 ≤ -0.42593 ∧
    abelPosErrAux D_ov4Q 27 ≤ 1.2834 ∧ abelNegErrAux D_ov4Q 27 ≤ 1.2834 ∧
    ∀ v, D_ov4Q v ≤ 1.2834 := by
  refine ⟨?_, ?_, ?_, ?_, fun v => ?_⟩
  · norm_num [abelPosSumAux, D_ov4Q, lowDeficitTQ, lowDeficitFQ]
  · norm_num [abelNegSumAux, D_ov4Q, lowDeficitTQ, lowDeficitFQ]
  · norm_num [abelPosErrAux, D_ov4Q, lowDeficitTQ, lowDeficitFQ]
  · norm_num [abelNegErrAux, D_ov4Q, lowDeficitTQ, lowDeficitFQ]
  · rcases v with _ | _ | v
    · norm_num [D_ov4Q, lowDeficitFQ, lowDeficitTQ]
    · norm_num [D_ov4Q, lowDeficitFQ, lowDeficitTQ]
    · unfold D_ov4Q; linarith [lowDeficitFQ_le_of_ge2 (by omega : 2 ≤ v + 2), lowDeficitTQ_le_of_ge4 (by omega : 4 ≤ 2 * (v + 2))]

private lemma abel_mod01_eval :
    abelPosSumAux D_mod01Q 27 ≤ 1.32105 ∧ abelNegSumAux D_mod01Q 27 ≤ -0.41344 ∧
    abelPosErrAux D_mod01Q 27 ≤ 1.3672 ∧ abelNegErrAux D_mod01Q 27 ≤ 1.3672 ∧
    ∀ v, D_mod01Q v ≤ 1.2980 := by
  refine ⟨?_, ?_, ?_, ?_, fun v => ?_⟩
  · norm_num [abelPosSumAux, D_mod01Q, lowDeficitTQ, lowDeficitFQ]
  · norm_num [abelNegSumAux, D_mod01Q, lowDeficitTQ, lowDeficitFQ]
  · norm_num [abelPosErrAux, D_mod01Q, lowDeficitTQ, lowDeficitFQ]
  · norm_num [abelNegErrAux, D_mod01Q, lowDeficitTQ, lowDeficitFQ]
  · rcases v with _ | _ | v
    · norm_num [D_mod01Q, lowDeficitFQ, lowDeficitTQ]
    · norm_num [D_mod01Q, lowDeficitFQ, lowDeficitTQ]
    · unfold D_mod01Q
      have h1 := (lowDeficitFQ_le_of_ge2 (by omega : 2 ≤ v + 2)).trans (by norm_num : (0.4033 : ℚ) ≤ 0.649)
      have h2 := (lowDeficitTQ_le_of_ge4 (by omega : 4 ≤ 2 * (v + 2))).trans (by norm_num : (0.3687 : ℚ) ≤ 0.649)
      linarith [max_le h1 h2]

def D_mod2_tbl : ℕ → ℚ
  | 1 => 55283 / 20000
  | 2 => 83487 / 50000
  | 3 => 17407 / 10000
  | 4 => 12093 / 10000
  | 5 => 9301 / 10000
  | 6 => 7527 / 10000
  | 7 => 157 / 250
  | 8 => 5347 / 10000
  | 9 => 4617 / 10000
  | 10 => 2011 / 5000
  | 11 => 353 / 1000
  | 12 => 777 / 2500
  | 13 => 343 / 1250
  | 14 => 97 / 400
  | 15 => 267 / 1250
  | 16 => 1881 / 10000
  | 17 => 411 / 2500
  | 18 => 1431 / 10000
  | 19 => 123 / 1000
  | 20 => 261 / 2500
  | 21 => 871 / 10000
  | 22 => 707 / 10000
  | 23 => 69 / 1250
  | 24 => 81 / 2000
  | 25 => 133 / 5000
  | 26 => 129 / 10000
  | _ => 0

private lemma D_mod2Q_eq_tbl (v : ℕ) : D_mod2Q v = D_mod2_tbl v := by
  by_cases hv : v < 27
  · interval_cases v <;> norm_num [D_mod2Q, D_mod2_tbl, lowDeficitTQ, lowDeficitFQ]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 27 ≤ v)
    unfold D_mod2Q
    rw [lowDeficitFQ_of_ge (by omega), lowDeficitTQ_of_ge (by omega), lowDeficitTQ_of_ge (by omega)]
    norm_num
    rfl

private lemma abel_mod2_eval :
    abelPosSumAux D_mod2_tbl 27 ≤ 2.78781 ∧ abelNegSumAux D_mod2_tbl 27 ≤ -0.83456 ∧
    abelPosErrAux D_mod2_tbl 27 ≤ 2.8352 ∧ abelNegErrAux D_mod2_tbl 27 ≤ 2.8352 ∧
    ∀ v, D_mod2_tbl v ≤ 2.7642 := by
  refine ⟨?_, ?_, ?_, ?_, fun v => ?_⟩
  · norm_num [abelPosSumAux, D_mod2_tbl]
  · norm_num [abelNegSumAux, D_mod2_tbl]
  · norm_num [abelPosErrAux, D_mod2_tbl]
  · norm_num [abelNegErrAux, D_mod2_tbl]
  · by_cases hv : v < 27
    · interval_cases v <;> norm_num [D_mod2_tbl]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 27 ≤ v)
      have h0 : D_mod2_tbl (k + 27) = 0 := rfl
      rw [h0]; norm_num

private lemma abel_close_helper (S A s cbrt lA : ℝ)
    (PS NS PE NE Dmax PS_b NS_b PE_b NE_b Dmax_b cA cSq cL2 cL cC : ℝ)
    (hA : 0 ≤ A) (hs : 0 ≤ s) (hl : 0 ≤ lA) (hcbrt : cbrt ≤ s / 4)
    (hS : S ≤ (1.1056 * PS + 0.9212 * NS) * A + (1.387 * Dmax + 0.785 * NE) * s +
      1.769 * NE * cbrt + (2 * PE + 0.81 * NE) * lA ^ 2 + (10 * PE + 14.4 * NE) * lA + (35 * PE + 116 * NE))
    (hPS : PS ≤ PS_b) (hNS : NS ≤ NS_b) (hPE : PE ≤ PE_b) (hNE : NE ≤ NE_b) (hDmax : Dmax ≤ Dmax_b)
    (hNE0 : 0 ≤ NE)
    (hcA : 1.1056 * PS_b + 0.9212 * NS_b ≤ cA)
    (hcSq : 1.387 * Dmax_b + 0.785 * NE_b + 1.769 * NE_b / 4 ≤ cSq)
    (hcL2 : 2 * PE_b + 0.81 * NE_b ≤ cL2)
    (hcL : 10 * PE_b + 14.4 * NE_b ≤ cL)
    (hcC : 35 * PE_b + 116 * NE_b ≤ cC) :
    S ≤ cA * A + cSq * s + cL2 * lA ^ 2 + cL * lA + cC := by
  have h1 : (1.1056 * PS + 0.9212 * NS) * A ≤ cA * A :=
    mul_le_mul_of_nonneg_right (by linarith) hA
  have h2 : (1.387 * Dmax + 0.785 * NE) * s + 1.769 * NE * cbrt ≤ cSq * s := by
    have hcb : 1.769 * NE * cbrt ≤ (1.769 * NE_b / 4) * s := by
      have hdiv_le : 1.769 * NE / 4 ≤ 1.769 * NE_b / 4 := by linarith
      calc 1.769 * NE * cbrt ≤ 1.769 * NE * (s / 4) := mul_le_mul_of_nonneg_left hcbrt (by positivity)
        _ = (1.769 * NE / 4) * s := by ring
        _ ≤ (1.769 * NE_b / 4) * s := mul_le_mul_of_nonneg_right hdiv_le hs
    have hsq : (1.387 * Dmax + 0.785 * NE) * s ≤ (1.387 * Dmax_b + 0.785 * NE_b) * s :=
      mul_le_mul_of_nonneg_right (by linarith) hs
    have hcSq_s : (1.387 * Dmax_b + 0.785 * NE_b + 1.769 * NE_b / 4) * s ≤ cSq * s :=
      mul_le_mul_of_nonneg_right hcSq hs
    linarith
  have h3 : (2 * PE + 0.81 * NE) * lA ^ 2 ≤ cL2 * lA ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have h4 : (10 * PE + 14.4 * NE) * lA ≤ cL * lA :=
    mul_le_mul_of_nonneg_right (by linarith) hl
  linarith

private lemma regime_abel_le {k A : ℕ} (hk2 : 2 ≤ k) (hA : 4096 ≤ A) :
    (∑ p ∈ A.factorial.primeFactors, (regimeDeficitQ k (A.factorial.factorization p) : ℝ) * Real.log p) ≤
      if k = 2 then 1.23372 * A + 3.84 * Real.sqrt A + 4.13 * (Real.log A) ^ 2 + 35.82 * Real.log A + 222
      else if k = 4 then 1.02652 * A + 3.36 * Real.sqrt A + 3.61 * (Real.log A) ^ 2 + 31.32 * Real.log A + 194
      else if k % 3 = 2 then 2.31341 * A + 7.32 * Real.sqrt A + 7.97 * (Real.log A) ^ 2 + 69.18 * Real.log A + 429
      else 1.07970 * A + 3.48 * Real.sqrt A + 3.85 * (Real.log A) ^ 2 + 33.36 * Real.log A + 207 := by
  have hApos : (0 : ℝ) ≤ A := by positivity
  have hsq_nn : 0 ≤ Real.sqrt A := Real.sqrt_nonneg _
  have hlog_nn : 0 ≤ Real.log A := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ A))
  have hcbrt := cbrt_le_sqrt_div_four hA
  have hA729 : 729 ≤ A := by omega
  unfold regimeDeficitQ
  split_ifs with hk2_eq hk4_eq hmod2
  · have hnn : ∀ v, 0 ≤ D_avg2Q v := fun v => add_nonneg (lowDeficitTQ_nonneg v) (lowDeficitFQ_nonneg v)
    have h0 : ∀ v, 27 ≤ v → D_avg2Q v = 0 := fun v hv => by
      unfold D_avg2Q; rw [lowDeficitTQ_of_ge hv, lowDeficitFQ_of_ge hv, add_zero]
    have ⟨hPS, hNS, hPE, hNE, hMax⟩ := abel_avg2_eval
    have hsum := sum_abel_factorial_le D_avg2Q hnn h0 1.4662 hMax hA729
    have hPSr : (abelPosSumAux D_avg2Q 27 : ℝ) ≤ 1.46676 := by
      have : (abelPosSumAux D_avg2Q 27 : ℝ) ≤ ((1.46676 : ℚ) : ℝ) := by exact_mod_cast hPS
      linarith [show ((1.46676 : ℚ) : ℝ) = 1.46676 by norm_num]
    have hNSr : (abelNegSumAux D_avg2Q 27 : ℝ) ≤ -0.42112 := by
      have : (abelNegSumAux D_avg2Q 27 : ℝ) ≤ ((-0.42112 : ℚ) : ℝ) := by exact_mod_cast hNS
      linarith [show ((-0.42112 : ℚ) : ℝ) = -0.42112 by norm_num]
    have hPEr : (abelPosErrAux D_avg2Q 27 : ℝ) ≤ 1.4680 := by
      have : (abelPosErrAux D_avg2Q 27 : ℝ) ≤ ((1.4680 : ℚ) : ℝ) := by exact_mod_cast hPE
      linarith [show ((1.4680 : ℚ) : ℝ) = 1.4680 by norm_num]
    have hNEr : (abelNegErrAux D_avg2Q 27 : ℝ) ≤ 1.4680 := by
      have : (abelNegErrAux D_avg2Q 27 : ℝ) ≤ ((1.4680 : ℚ) : ℝ) := by exact_mod_cast hNE
      linarith [show ((1.4680 : ℚ) : ℝ) = 1.4680 by norm_num]
    have hDmaxr : ((1.4662 : ℚ) : ℝ) ≤ 1.4662 := by norm_num
    have hNE0 : (0 : ℝ) ≤ (abelNegErrAux D_avg2Q 27 : ℝ) := by exact_mod_cast abelNegErrAux_nonneg D_avg2Q 27
    exact abel_close_helper _ A (Real.sqrt A) (A ^ ((1 : ℝ) / 3)) (Real.log A)
      _ _ _ _ _ 1.46676 (-0.42112) 1.4680 1.4680 1.4662 1.23372 3.84 4.13 35.82 222
      hApos hsq_nn hlog_nn hcbrt hsum hPSr hNSr hPEr hNEr hDmaxr hNE0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hnn : ∀ v, 0 ≤ D_ov4Q v := fun v => add_nonneg (lowDeficitFQ_nonneg v) (lowDeficitTQ_nonneg (2 * v))
    have h0 : ∀ v, 27 ≤ v → D_ov4Q v = 0 := fun v hv => by
      unfold D_ov4Q; rw [lowDeficitFQ_of_ge hv, lowDeficitTQ_of_ge (by omega), add_zero]
    have ⟨hPS, hNS, hPE, hNE, hMax⟩ := abel_ov4_eval
    have hsum := sum_abel_factorial_le D_ov4Q hnn h0 1.2834 hMax hA729
    have hPSr : (abelPosSumAux D_ov4Q 27 : ℝ) ≤ 1.28336 := by
      have : (abelPosSumAux D_ov4Q 27 : ℝ) ≤ ((1.28336 : ℚ) : ℝ) := by exact_mod_cast hPS
      linarith [show ((1.28336 : ℚ) : ℝ) = 1.28336 by norm_num]
    have hNSr : (abelNegSumAux D_ov4Q 27 : ℝ) ≤ -0.42593 := by
      have : (abelNegSumAux D_ov4Q 27 : ℝ) ≤ ((-0.42593 : ℚ) : ℝ) := by exact_mod_cast hNS
      linarith [show ((-0.42593 : ℚ) : ℝ) = -0.42593 by norm_num]
    have hPEr : (abelPosErrAux D_ov4Q 27 : ℝ) ≤ 1.2834 := by
      have : (abelPosErrAux D_ov4Q 27 : ℝ) ≤ ((1.2834 : ℚ) : ℝ) := by exact_mod_cast hPE
      linarith [show ((1.2834 : ℚ) : ℝ) = 1.2834 by norm_num]
    have hNEr : (abelNegErrAux D_ov4Q 27 : ℝ) ≤ 1.2834 := by
      have : (abelNegErrAux D_ov4Q 27 : ℝ) ≤ ((1.2834 : ℚ) : ℝ) := by exact_mod_cast hNE
      linarith [show ((1.2834 : ℚ) : ℝ) = 1.2834 by norm_num]
    have hDmaxr : ((1.2834 : ℚ) : ℝ) ≤ 1.2834 := by norm_num
    have hNE0 : (0 : ℝ) ≤ (abelNegErrAux D_ov4Q 27 : ℝ) := by exact_mod_cast abelNegErrAux_nonneg D_ov4Q 27
    exact abel_close_helper _ A (Real.sqrt A) (A ^ ((1 : ℝ) / 3)) (Real.log A)
      _ _ _ _ _ 1.28336 (-0.42593) 1.2834 1.2834 1.2834 1.02652 3.36 3.61 31.32 194
      hApos hsq_nn hlog_nn hcbrt hsum hPSr hNSr hPEr hNEr hDmaxr hNE0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · simp only [D_mod2Q_eq_tbl]
    have hnn : ∀ v, 0 ≤ D_mod2_tbl v := fun v => by
      rw [← D_mod2Q_eq_tbl]; unfold D_mod2Q
      exact (mul_nonneg (by norm_num) (lowDeficitFQ_nonneg v)).trans (le_trans (le_max_right _ _) (le_max_right _ _))
    have h0 : ∀ v, 27 ≤ v → D_mod2_tbl v = 0 := fun v hv => by
      rw [← D_mod2Q_eq_tbl]; unfold D_mod2Q
      rw [lowDeficitFQ_of_ge hv, lowDeficitTQ_of_ge hv, lowDeficitTQ_of_ge (by omega)]
      norm_num
    have ⟨hPS, hNS, hPE, hNE, hMax⟩ := abel_mod2_eval
    have hsum := sum_abel_factorial_le D_mod2_tbl hnn h0 2.7642 hMax hA729
    have hPSr : (abelPosSumAux D_mod2_tbl 27 : ℝ) ≤ 2.78781 := by
      have : (abelPosSumAux D_mod2_tbl 27 : ℝ) ≤ ((2.78781 : ℚ) : ℝ) := by exact_mod_cast hPS
      linarith [show ((2.78781 : ℚ) : ℝ) = 2.78781 by norm_num]
    have hNSr : (abelNegSumAux D_mod2_tbl 27 : ℝ) ≤ -0.83456 := by
      have : (abelNegSumAux D_mod2_tbl 27 : ℝ) ≤ ((-0.83456 : ℚ) : ℝ) := by exact_mod_cast hNS
      linarith [show ((-0.83456 : ℚ) : ℝ) = -0.83456 by norm_num]
    have hPEr : (abelPosErrAux D_mod2_tbl 27 : ℝ) ≤ 2.8352 := by
      have : (abelPosErrAux D_mod2_tbl 27 : ℝ) ≤ ((2.8352 : ℚ) : ℝ) := by exact_mod_cast hPE
      linarith [show ((2.8352 : ℚ) : ℝ) = 2.8352 by norm_num]
    have hNEr : (abelNegErrAux D_mod2_tbl 27 : ℝ) ≤ 2.8352 := by
      have : (abelNegErrAux D_mod2_tbl 27 : ℝ) ≤ ((2.8352 : ℚ) : ℝ) := by exact_mod_cast hNE
      linarith [show ((2.8352 : ℚ) : ℝ) = 2.8352 by norm_num]
    have hDmaxr : ((2.7642 : ℚ) : ℝ) ≤ 2.7642 := by norm_num
    have hNE0 : (0 : ℝ) ≤ (abelNegErrAux D_mod2_tbl 27 : ℝ) := by exact_mod_cast abelNegErrAux_nonneg D_mod2_tbl 27
    exact abel_close_helper _ A (Real.sqrt A) (A ^ ((1 : ℝ) / 3)) (Real.log A)
      _ _ _ _ _ 2.78781 (-0.83456) 2.8352 2.8352 2.7642 2.31341 7.32 7.97 69.18 429
      hApos hsq_nn hlog_nn hcbrt hsum hPSr hNSr hPEr hNEr hDmaxr hNE0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hnn : ∀ v, 0 ≤ D_mod01Q v := fun v =>
      mul_nonneg (by norm_num) ((lowDeficitFQ_nonneg v).trans (le_max_left _ _))
    have h0 : ∀ v, 27 ≤ v → D_mod01Q v = 0 := fun v hv => by
      unfold D_mod01Q; rw [lowDeficitFQ_of_ge hv, lowDeficitTQ_of_ge (by omega)]; norm_num
    have ⟨hPS, hNS, hPE, hNE, hMax⟩ := abel_mod01_eval
    have hsum := sum_abel_factorial_le D_mod01Q hnn h0 1.2980 hMax hA729
    have hPSr : (abelPosSumAux D_mod01Q 27 : ℝ) ≤ 1.32105 := by
      have : (abelPosSumAux D_mod01Q 27 : ℝ) ≤ ((1.32105 : ℚ) : ℝ) := by exact_mod_cast hPS
      linarith [show ((1.32105 : ℚ) : ℝ) = 1.32105 by norm_num]
    have hNSr : (abelNegSumAux D_mod01Q 27 : ℝ) ≤ -0.41344 := by
      have : (abelNegSumAux D_mod01Q 27 : ℝ) ≤ ((-0.41344 : ℚ) : ℝ) := by exact_mod_cast hNS
      linarith [show ((-0.41344 : ℚ) : ℝ) = -0.41344 by norm_num]
    have hPEr : (abelPosErrAux D_mod01Q 27 : ℝ) ≤ 1.3672 := by
      have : (abelPosErrAux D_mod01Q 27 : ℝ) ≤ ((1.3672 : ℚ) : ℝ) := by exact_mod_cast hPE
      linarith [show ((1.3672 : ℚ) : ℝ) = 1.3672 by norm_num]
    have hNEr : (abelNegErrAux D_mod01Q 27 : ℝ) ≤ 1.3672 := by
      have : (abelNegErrAux D_mod01Q 27 : ℝ) ≤ ((1.3672 : ℚ) : ℝ) := by exact_mod_cast hNE
      linarith [show ((1.3672 : ℚ) : ℝ) = 1.3672 by norm_num]
    have hDmaxr : ((1.2980 : ℚ) : ℝ) ≤ 1.2980 := by norm_num
    have hNE0 : (0 : ℝ) ≤ (abelNegErrAux D_mod01Q 27 : ℝ) := by exact_mod_cast abelNegErrAux_nonneg D_mod01Q 27
    exact abel_close_helper _ A (Real.sqrt A) (A ^ ((1 : ℝ) / 3)) (Real.log A)
      _ _ _ _ _ 1.32105 (-0.41344) 1.3672 1.3672 1.2980 1.07970 3.48 3.85 33.36 207
      hApos hsq_nn hlog_nn hcbrt hsum hPSr hNSr hPEr hNEr hDmaxr hNE0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 400000 in
theorem suranyi_gt_cutoff {A B k : ℕ}
    (hA : 4000 < A) (hAB : A ≤ B) (hk2 : 2 ≤ k) (hk_lt_A : k ≤ A)
    (hEq : A.factorial = ∏ i ∈ Finset.range k, (B + 1 + i))
    (hk_regime :
      (k = 2 ∧ 45000 < A) ∨
      (k = 4 ∧ 15000 < A) ∨
      (3 ≤ k ∧ k ≤ 15 ∧ k % 3 = 0 ∧ 6000 < A) ∨
      (5 ≤ k ∧ k ≤ 14 ∧ k % 3 = 2 ∧ 11000 < A) ∨
      (7 ≤ k ∧ k ≤ 13 ∧ k % 3 = 1 ∧ 10000 < A) ∨
      (16 ≤ k ∧ 100000 < A ∧ (k : ℝ) < 1.004 * (Real.log A / Real.log 2)))
    (hblocks : ∀ e ∈ blocks B k,
      (if e.swap then (0.14899 : ℝ) else 0.31718) * Real.log e.Q
        + (if e.swap then (0.31718 : ℝ) else 0.14899) * Real.log e.L
        - ∑ p ∈ (e.Q * e.L).primeFactors, blockDeficit e.Q e.L e.swap p * Real.log (p : ℝ)
        ≤ max (Real.log e.L / 3) 8.8 + 7) :
    False := by
  have hB1 : 1 ≤ B := by omega
  have hA4096 : 4096 ≤ A := by
    rcases hk_regime with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, h, _⟩ <;> omega
  have hsum_b := blocks_ineq_sum (blocks B k) (blocks_valid B k) hblocks
  rw [sumW_eq_foldl_real] at hsum_b
  change 0.13283 * (blocks B k).foldl (fun acc e => acc + (e.w : ℝ) * Real.log e.Q) 0 ≤
    blockPrimeSum B k + 16.0 * (sumW k : ℝ) at hsum_b
  have hlog_sum := blocks_log_sum_ge B k hB1
  have hfac_prod : A.factorial ≤ (B + k) ^ k := by
    rw [hEq]
    calc ∏ i ∈ Finset.range k, (B + 1 + i)
        ≤ ∏ _i ∈ Finset.range k, (B + k) := Finset.prod_le_prod' fun i hi => by
          have := Finset.mem_range.mp hi; omega
      _ = (B + k) ^ k := by simp
  have hlog_fac : Real.log (A.factorial) ≤ (k : ℝ) * Real.log (B + 1) + k := by
    have hfac_r : (A.factorial : ℝ) ≤ ((B + k : ℕ) : ℝ) ^ k := by exact_mod_cast hfac_prod
    have h1 : Real.log (A.factorial) ≤ Real.log (((B + k : ℕ) : ℝ) ^ k) :=
      Real.log_le_log (by exact_mod_cast Nat.factorial_pos A) hfac_r
    rw [Real.log_pow] at h1
    have hB1_pos : (0 : ℝ) < B + 1 := by positivity
    have hBk_pos : (0 : ℝ) < ((B + k : ℕ) : ℝ) := by positivity
    have hratio : ((B + k : ℕ) : ℝ) / (B + 1 : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hB1_pos]; exact_mod_cast (by omega : B + k ≤ 2 * (B + 1))
    have hdiff : Real.log ((B + k : ℕ) : ℝ) - Real.log (B + 1 : ℝ) ≤ 1 := by
      rw [← Real.log_div hBk_pos.ne' hB1_pos.ne']
      linarith [Real.log_le_sub_one_of_pos (div_pos hBk_pos hB1_pos)]
    nlinarith
  have hfac_lo := log_factorial_ge A
  have hk_pos : (0 : ℝ) < k := by positivity
  have h_lhs_main : 0.13283 * ((logWeight k : ℝ) / k) * ((A : ℝ) * Real.log A - A) ≤
      blockPrimeSum B k + 16.0 * (sumW k : ℝ) + 0.13283 * (logWeight k : ℝ) := by
    have hw_nn : (0 : ℝ) ≤ logWeight k := by positivity
    have hmul : (logWeight k : ℝ) / k * ((A : ℝ) * Real.log A - A) ≤
        (logWeight k : ℝ) * Real.log (B + 1) + (logWeight k : ℝ) := by
      have hdiv : ((A : ℝ) * Real.log A - A) / k ≤ Real.log (B + 1) + 1 := by
        rw [div_le_iff₀ hk_pos]; linarith
      calc (logWeight k : ℝ) / k * ((A : ℝ) * Real.log A - A)
          = (logWeight k : ℝ) * (((A : ℝ) * Real.log A - A) / k) := by ring
        _ ≤ (logWeight k : ℝ) * (Real.log (B + 1) + 1) := mul_le_mul_of_nonneg_left hdiv hw_nn
        _ = (logWeight k : ℝ) * Real.log (B + 1) + (logWeight k : ℝ) := by ring
    nlinarith
  have hps_le := sum_lowDeficit_blocks_le hk2 (by omega) hEq
  have habel := regime_abel_le (k := k) hk2 hA4096
  have hlog4 : Real.log 4 < 1.387 := by
    have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]; linarith [Real.log_two_lt_d9]
  have hsw_k_nn : (0 : ℝ) ≤ (sumW k : ℝ) * (k : ℝ) := by positivity
  have h0817 : 0.81718 * (sumW k : ℝ) * (Real.log 4 * k) ≤ 1.134 * (sumW k : ℝ) * (k : ℝ) := by
    calc 0.81718 * (sumW k : ℝ) * (Real.log 4 * k)
        = (0.81718 * Real.log 4) * ((sumW k : ℝ) * (k : ℝ)) := by ring
      _ ≤ 1.134 * ((sumW k : ℝ) * (k : ℝ)) := by gcongr; linarith
      _ = 1.134 * (sumW k : ℝ) * (k : ℝ) := by ring
  have hA_pos : (0 : ℝ) < A := by positivity
  have hlogA_bound := log_le_sqrt_quarter A (by omega)
  set s := Real.sqrt A
  set q := Real.sqrt s
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hq_nn : 0 ≤ q := Real.sqrt_nonneg _
  have hq_sq : q * q = s := Real.mul_self_sqrt hs_nn
  have hs_sq : s * s = A := Real.mul_self_sqrt (by positivity)
  have hlogA_nn : 0 ≤ Real.log A := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ A))
  have hlog_sq_le : (Real.log A) ^ 2 ≤ 0.072 * s + 3.8 * q + 51 := by
    have h1 : (Real.log A) ^ 2 ≤ (4 * q / 15 + 7.1) ^ 2 := by nlinarith
    have h2 : (4 * q / 15 + 7.1) ^ 2 = (16 / 225) * (q * q) + (56.8 / 15) * q + 50.41 := by ring
    rw [hq_sq] at h2; linarith
  have hlog2_lo : 0.69314 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_pow_mul : ∀ (p : ℕ) (r : ℝ), 0 < r → (2 : ℝ) ^ p * r ≤ A →
      (p : ℝ) * Real.log 2 + (1 - 1 / r) ≤ Real.log A := by
    intro p r hr hpr
    have h1 : Real.log ((2 : ℝ) ^ p * r) ≤ Real.log A := Real.log_le_log (by positivity) hpr
    rw [Real.log_mul (by positivity) hr.ne', Real.log_pow] at h1
    have h2 : Real.log (1 / r) ≤ 1 / r - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by norm_num) hr.ne', Real.log_one, zero_sub] at h2
    linarith
  have hs_le_div : ∀ s₀ : ℝ, 0 < s₀ → s₀ ≤ s →
      s ≤ (A : ℝ) / s₀ ∧ s * Real.log A ≤ (A : ℝ) * Real.log A / s₀ := by
    intro s₀ hs₀ hss₀
    have h1 : s * s₀ ≤ s * s := mul_le_mul_of_nonneg_left hss₀ hs_nn
    rw [hs_sq] at h1
    have hdiv : s ≤ (A : ℝ) / s₀ := (le_div_iff₀ hs₀).mpr h1
    refine ⟨hdiv, ?_⟩
    calc s * Real.log A ≤ ((A : ℝ) / s₀) * Real.log A := mul_le_mul_of_nonneg_right hdiv hlogA_nn
      _ = (A : ℝ) * Real.log A / s₀ := by ring
  have h1_lt : (1 : ℝ) < Real.log A := by
    have h4A : (2 : ℝ) ^ (2 : ℕ) ≤ A := by exact_mod_cast (by omega : 4 ≤ A)
    have hle := Real.log_le_log (by positivity) h4A
    rw [Real.log_pow] at hle
    push_cast at hle
    linarith only [hle, hlog2_lo]
  have hAlogA_nn : 0 ≤ (A : ℝ) * Real.log A - A := by nlinarith only [h1_lt, hA_pos]
  rcases hk_regime with ⟨rfl, hA45⟩ | ⟨rfl, hA15⟩ | ⟨h3, h15, hm, hA6⟩ | ⟨h5, h14, hm, hA11⟩ |
      ⟨h7, h13, hm, hA10⟩ | ⟨h16, hA100, hk_log⟩
  · -- k = 2, A > 45000
    simp only [ite_true] at habel
    have hlw : (logWeight 2 : ℝ) = 2 := by norm_num [logWeight]
    have hsw : (sumW 2 : ℝ) = 2 := by norm_num [sumW]
    rw [hlw] at h_lhs_main
    rw [hsw] at h_lhs_main h0817 hps_le
    have hs_ge : 212 ≤ s := by rw [Real.le_sqrt' (by norm_num)]; exact_mod_cast (by omega : 212 ^ 2 ≤ A)
    have hq_ge : 14 ≤ q := by rw [Real.le_sqrt' (by norm_num)]; linarith only [hs_ge]
    have ⟨hs_A, _⟩ := hs_le_div 212 (by norm_num) hs_ge
    have hq_s : q ≤ s / 14 := (le_div_iff₀ (by norm_num)).mpr (by rw [← hq_sq]; exact mul_le_mul_of_nonneg_left hq_ge hq_nn)
    have hlog_gt : 10.66 < Real.log A := by
      have hpr : (2 : ℝ) ^ (15 : ℕ) * (137 / 100 : ℝ) ≤ A := by
        calc (2 : ℝ) ^ (15 : ℕ) * (137 / 100 : ℝ) ≤ ((44893 : ℕ) : ℝ) := by norm_num
          _ ≤ A := by exact_mod_cast (by omega : 44893 ≤ A)
      linarith only [hlog_pow_mul 15 (137 / 100 : ℝ) (by norm_num) hpr, hlog2_lo]
    have hA_gt : (45000 : ℝ) < A := by exact_mod_cast hA45
    have h3 : 4.13 * (Real.log A) ^ 2 + 35.82 * Real.log A ≤
        4.13 * (0.072 * s + 3.8 * q + 51) + 35.82 * (4 * q / 15 + 7.1) := by
      nlinarith only [hlog_sq_le, hlogA_bound]
    have h5 : q ≤ (A : ℝ) / (14 * 212) := by linarith only [hs_A, hq_s]
    have hnet : 0.13283 * ((A : ℝ) * Real.log A) ≤ 1.395 * (A : ℝ) + 730 := by
      linarith only [h_lhs_main, hps_le, habel, h0817, hs_A, h3, h5]
    have hmul : 0.13283 * 10.66 * (A : ℝ) < 0.13283 * ((A : ℝ) * Real.log A) := by
      nlinarith only [hlog_gt, hA_pos]
    linarith only [hmul, hnet, hA_gt]
  · -- k = 4, A > 15000
    simp only [show (4 : ℕ) ≠ 2 by omega, ite_false, ite_true] at habel
    have hlw : (logWeight 4 : ℝ) = 4 := by norm_num [logWeight]
    have hsw : (sumW 4 : ℝ) = 2 := by norm_num [sumW]
    rw [hlw] at h_lhs_main
    rw [hsw] at h_lhs_main h0817 hps_le
    have hs_ge : 122 ≤ s := by rw [Real.le_sqrt' (by norm_num)]; exact_mod_cast (by omega : 122 ^ 2 ≤ A)
    have hq_ge : 11 ≤ q := by rw [Real.le_sqrt' (by norm_num)]; linarith only [hs_ge]
    have ⟨hs_A, _⟩ := hs_le_div 122 (by norm_num) hs_ge
    have hq_s : q ≤ s / 11 := (le_div_iff₀ (by norm_num)).mpr (by rw [← hq_sq]; exact mul_le_mul_of_nonneg_left hq_ge hq_nn)
    have hlog_gt : 9.60 < Real.log A := by
      have hpr : (2 : ℝ) ^ (14 : ℕ) * (91 / 100 : ℝ) ≤ A := by
        calc (2 : ℝ) ^ (14 : ℕ) * (91 / 100 : ℝ) ≤ ((14910 : ℕ) : ℝ) := by norm_num
          _ ≤ A := by exact_mod_cast (by omega : 14910 ≤ A)
      linarith only [hlog_pow_mul 14 (91 / 100 : ℝ) (by norm_num) hpr, hlog2_lo]
    have hA_gt : (15000 : ℝ) < A := by exact_mod_cast hA15
    have h3 : 3.61 * (Real.log A) ^ 2 + 31.32 * Real.log A ≤
        3.61 * (0.072 * s + 3.8 * q + 51) + 31.32 * (4 * q / 15 + 7.1) := by
      nlinarith only [hlog_sq_le, hlogA_bound]
    have h5 : q ≤ (A : ℝ) / (11 * 122) := by linarith only [hs_A, hq_s]
    have hnet : 0.13283 * ((A : ℝ) * Real.log A) ≤ 1.206 * (A : ℝ) + 650 := by
      linarith only [h_lhs_main, hps_le, habel, h0817, hs_A, h3, h5]
    have hmul : 0.13283 * 9.60 * (A : ℝ) < 0.13283 * ((A : ℝ) * Real.log A) := by
      nlinarith only [hlog_gt, hA_pos]
    linarith only [hmul, hnet, hA_gt]
  · -- k % 3 = 0, 3 ≤ k ≤ 15, A > 6000
    simp only [show k ≠ 2 by omega, show k ≠ 4 by omega, show k % 3 ≠ 2 by omega, ite_false] at habel
    have hlw_eq := (logWeight_eq_mod k).2.1 hm h3
    have hlw_r : (logWeight k : ℝ) / k = 4 / 3 := by
      have : 3 * (logWeight k : ℝ) = 4 * k := by exact_mod_cast hlw_eq
      rw [div_eq_iff hk_pos.ne']; linarith only [this]
    have hlw_le : (logWeight k : ℝ) ≤ 20 := by
      have : 3 * logWeight k = 4 * k := hlw_eq
      exact_mod_cast (by omega : logWeight k ≤ 20)
    have hsw_eq := (sumW_bounds k).1 hm h3
    have hsw_le : (sumW k : ℝ) ≤ 10 := by exact_mod_cast (by omega : sumW k ≤ 10)
    have hk_r : (k : ℝ) ≤ 15 := by exact_mod_cast h15
    have hsw_k : (sumW k : ℝ) * k ≤ 150 := by nlinarith
    have hs_ge : 77 ≤ s := by rw [Real.le_sqrt' (by norm_num)]; exact_mod_cast (by omega : 77 ^ 2 ≤ A)
    have hq_ge : 8 ≤ q := by rw [Real.le_sqrt' (by norm_num)]; linarith only [hs_ge]
    have ⟨hs_A, _⟩ := hs_le_div 77 (by norm_num) hs_ge
    have hq_s : q ≤ s / 8 := (le_div_iff₀ (by norm_num)).mpr (by rw [← hq_sq]; exact mul_le_mul_of_nonneg_left hq_ge hq_nn)
    have hlog_gt : 8.64 < Real.log A := by
      have hpr : (2 : ℝ) ^ (13 : ℕ) * (73 / 100 : ℝ) ≤ A := by
        calc (2 : ℝ) ^ (13 : ℕ) * (73 / 100 : ℝ) ≤ ((5981 : ℕ) : ℝ) := by norm_num
          _ ≤ A := by exact_mod_cast (by omega : 5981 ≤ A)
      linarith only [hlog_pow_mul 13 (73 / 100 : ℝ) (by norm_num) hpr, hlog2_lo]
    have hA_gt : (6000 : ℝ) < A := by exact_mod_cast hA6
    have h_lhs_eq : 0.13283 * ((logWeight k : ℝ) / k) * ((A : ℝ) * Real.log A - A) =
        (0.13283 * (4 / 3)) * ((A : ℝ) * Real.log A - A) := by rw [hlw_r]
    have h3' : 3.85 * (Real.log A) ^ 2 + 33.36 * Real.log A ≤
        3.85 * (0.072 * s + 3.8 * q + 51) + 33.36 * (4 * q / 15 + 7.1) := by
      nlinarith only [hlog_sq_le, hlogA_bound]
    have h5 : q ≤ (A : ℝ) / (8 * 77) := by linarith only [hs_A, hq_s]
    have hnet : 0.17710 * ((A : ℝ) * Real.log A) ≤ 1.345 * (A : ℝ) + 980 := by
      linarith only [h_lhs_main, h_lhs_eq, hps_le, habel, h0817, hlw_le, hsw_le, hsw_k, hs_A, h3', h5, hAlogA_nn]
    have hmul : 0.17710 * 8.64 * (A : ℝ) < 0.17710 * ((A : ℝ) * Real.log A) := by
      nlinarith only [hlog_gt, hA_pos]
    linarith only [hmul, hnet, hA_gt]
  · -- k % 3 = 2, 5 ≤ k ≤ 14, A > 11000
    simp only [show k ≠ 2 by omega, show k ≠ 4 by omega, hm, ite_false, ite_true] at habel
    have hlw_eq := (logWeight_eq_mod k).2.2.2 hm h5
    have hlw_r : (logWeight k : ℝ) / k ≥ 12 / 5 := by
      rw [ge_iff_le, le_div_iff₀ hk_pos]
      have h_eq : 3 * logWeight k + 4 = 8 * k := by omega
      have h_eq_r : 3 * (logWeight k : ℝ) + 4 = 8 * k := by exact_mod_cast h_eq
      have hk5 : (5 : ℝ) ≤ k := by exact_mod_cast h5
      linarith only [h_eq_r, hk5]
    have h_lhs_ge : 0.31879 * ((A : ℝ) * Real.log A - A) ≤
        0.13283 * ((logWeight k : ℝ) / k) * ((A : ℝ) * Real.log A - A) := by
      nlinarith only [hlw_r, hAlogA_nn]
    have hlw_le : (logWeight k : ℝ) ≤ 36 := by
      have : 3 * logWeight k = 8 * k - 4 := hlw_eq
      exact_mod_cast (by omega : logWeight k ≤ 36)
    have hsw_eq := (sumW_bounds k).2.2 hm h5
    have hsw_le : (sumW k : ℝ) ≤ 20 := by exact_mod_cast (by omega : sumW k ≤ 20)
    have hk_r : (k : ℝ) ≤ 14 := by exact_mod_cast h14
    have hsw_k : (sumW k : ℝ) * k ≤ 280 := by nlinarith
    have hs_ge : 104 ≤ s := by rw [Real.le_sqrt' (by norm_num)]; exact_mod_cast (by omega : 104 ^ 2 ≤ A)
    have hq_ge : 10 ≤ q := by rw [Real.le_sqrt' (by norm_num)]; linarith only [hs_ge]
    have ⟨hs_A, _⟩ := hs_le_div 104 (by norm_num) hs_ge
    have hq_s : q ≤ s / 10 := (le_div_iff₀ (by norm_num)).mpr (by rw [← hq_sq]; exact mul_le_mul_of_nonneg_left hq_ge hq_nn)
    have hlog_gt : 9.26 < Real.log A := by
      have hpr : (2 : ℝ) ^ (13 : ℕ) * (134 / 100 : ℝ) ≤ A := by
        calc (2 : ℝ) ^ (13 : ℕ) * (134 / 100 : ℝ) ≤ ((10978 : ℕ) : ℝ) := by norm_num
          _ ≤ A := by exact_mod_cast (by omega : 10978 ≤ A)
      linarith only [hlog_pow_mul 13 (134 / 100 : ℝ) (by norm_num) hpr, hlog2_lo]
    have hA_gt : (11000 : ℝ) < A := by exact_mod_cast hA11
    have h3' : 7.97 * (Real.log A) ^ 2 + 69.18 * Real.log A ≤
        7.97 * (0.072 * s + 3.8 * q + 51) + 69.18 * (4 * q / 15 + 7.1) := by
      nlinarith only [hlog_sq_le, hlogA_bound]
    have h5' : q ≤ (A : ℝ) / (10 * 104) := by linarith only [hs_A, hq_s]
    have hnet : 0.31879 * ((A : ℝ) * Real.log A) ≤ 2.755 * (A : ℝ) + 1985 := by
      linarith only [h_lhs_main, h_lhs_ge, hps_le, habel, h0817, hlw_le, hsw_le, hsw_k, hs_A, h3', h5']
    have hmul : 0.31879 * 9.26 * (A : ℝ) < 0.31879 * ((A : ℝ) * Real.log A) := by
      nlinarith only [hlog_gt, hA_pos]
    linarith only [hmul, hnet, hA_gt]
  · -- k % 3 = 1, 7 ≤ k ≤ 13, A > 10000
    simp only [show k ≠ 2 by omega, show k ≠ 4 by omega, show k % 3 ≠ 2 by omega, ite_false] at habel
    have hlw_eq := (logWeight_eq_mod k).2.2.1 hm (by omega)
    have hlw_r : (logWeight k : ℝ) / k ≥ 8 / 7 := by
      rw [ge_iff_le, le_div_iff₀ hk_pos]
      have h_eq : 3 * logWeight k + 4 = 4 * k := by omega
      have : 3 * (logWeight k : ℝ) + 4 = 4 * k := by exact_mod_cast h_eq
      have hk7 : (7 : ℝ) ≤ k := by exact_mod_cast h7
      linarith only [this, hk7]
    have h_lhs_ge : 0.15180 * ((A : ℝ) * Real.log A - A) ≤
        0.13283 * ((logWeight k : ℝ) / k) * ((A : ℝ) * Real.log A - A) := by
      nlinarith only [hlw_r, hAlogA_nn]
    have hlw_le : (logWeight k : ℝ) ≤ 16 := by
      have : 3 * logWeight k = 4 * k - 4 := hlw_eq
      exact_mod_cast (by omega : logWeight k ≤ 16)
    have hsw_eq := (sumW_bounds k).2.1 hm (by omega)
    have hsw_le : (sumW k : ℝ) ≤ 8 := by exact_mod_cast (by omega : sumW k ≤ 8)
    have hk_r : (k : ℝ) ≤ 13 := by exact_mod_cast h13
    have hsw_k : (sumW k : ℝ) * k ≤ 104 := by nlinarith
    have hs_ge : 100 ≤ s := by rw [Real.le_sqrt' (by norm_num)]; exact_mod_cast (by omega : 100 ^ 2 ≤ A)
    have hq_ge : 10 ≤ q := by rw [Real.le_sqrt' (by norm_num)]; linarith only [hs_ge]
    have ⟨hs_A, _⟩ := hs_le_div 100 (by norm_num) hs_ge
    have hq_s : q ≤ s / 10 := (le_div_iff₀ (by norm_num)).mpr (by rw [← hq_sq]; exact mul_le_mul_of_nonneg_left hq_ge hq_nn)
    have hlog_gt : 9.19 < Real.log A := by
      have hpr : (2 : ℝ) ^ (13 : ℕ) * (122 / 100 : ℝ) ≤ A := by
        calc (2 : ℝ) ^ (13 : ℕ) * (122 / 100 : ℝ) ≤ ((9995 : ℕ) : ℝ) := by norm_num
          _ ≤ A := by exact_mod_cast (by omega : 9995 ≤ A)
      linarith only [hlog_pow_mul 13 (122 / 100 : ℝ) (by norm_num) hpr, hlog2_lo]
    have hA_gt : (10000 : ℝ) < A := by exact_mod_cast hA10
    have h3' : 3.85 * (Real.log A) ^ 2 + 33.36 * Real.log A ≤
        3.85 * (0.072 * s + 3.8 * q + 51) + 33.36 * (4 * q / 15 + 7.1) := by
      nlinarith only [hlog_sq_le, hlogA_bound]
    have h5' : q ≤ (A : ℝ) / (10 * 100) := by linarith only [hs_A, hq_s]
    have hnet : 0.15180 * ((A : ℝ) * Real.log A) ≤ 1.293 * (A : ℝ) + 895 := by
      linarith only [h_lhs_main, h_lhs_ge, hps_le, habel, h0817, hlw_le, hsw_le, hsw_k, hs_A, h3', h5']
    have hmul : 0.15180 * 9.19 * (A : ℝ) < 0.15180 * ((A : ℝ) * Real.log A) := by
      nlinarith only [hlog_gt, hA_pos]
    linarith only [hmul, hnet, hA_gt]
  · -- k ≥ 16, A > 100000, k < 1.004 * log A / log 2
    have hk_le_145 : (k : ℝ) ≤ 1.45 * Real.log A := by
      have h1004 : 1.004 / Real.log 2 ≤ 1.45 := by rw [div_le_iff₀ (by linarith only [hlog2_lo])]; linarith only [hlog2_lo]
      calc (k : ℝ) ≤ 1.004 * (Real.log A / Real.log 2) := hk_log.le
        _ = (1.004 / Real.log 2) * Real.log A := by ring
        _ ≤ 1.45 * Real.log A := mul_le_mul_of_nonneg_right h1004 hlogA_nn
    have hs_ge : 316 ≤ s := by rw [Real.le_sqrt' (by norm_num)]; exact_mod_cast (by omega : 316 ^ 2 ≤ A)
    have hq_ge : 17 ≤ q := by rw [Real.le_sqrt' (by norm_num)]; linarith only [hs_ge]
    have ⟨hs_A, _⟩ := hs_le_div 316 (by norm_num) hs_ge
    have hq_s : q ≤ s / 17 := (le_div_iff₀ (by norm_num)).mpr (by rw [← hq_sq]; exact mul_le_mul_of_nonneg_left hq_ge hq_nn)
    have hlog_gt : 11.42 < Real.log A := by
      have hpr : (2 : ℝ) ^ (16 : ℕ) * (3 / 2 : ℝ) ≤ A := by
        calc (2 : ℝ) ^ (16 : ℕ) * (3 / 2 : ℝ) ≤ ((98304 : ℕ) : ℝ) := by norm_num
          _ ≤ A := by exact_mod_cast (by omega : 98304 ≤ A)
      linarith only [hlog_pow_mul 16 (3 / 2 : ℝ) (by norm_num) hpr, hlog2_lo]
    have hA_gt : (100000 : ℝ) < A := by exact_mod_cast hA100
    have h5' : q ≤ (A : ℝ) / (17 * 316) := by linarith only [hs_A, hq_s]
    have hk_r16 : (16 : ℝ) ≤ k := by exact_mod_cast h16
    have hmod_cases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hmod_cases with hm | hm | hm
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at habel
      have hlw_eq := (logWeight_eq_mod k).2.1 hm (by omega)
      have hlw_r : (logWeight k : ℝ) / k ≥ 5 / 4 := by
        rw [ge_iff_le, le_div_iff₀ hk_pos]
        have : 3 * (logWeight k : ℝ) = 4 * k := by exact_mod_cast hlw_eq
        linarith only [this, hk_r16]
      have h_lhs_ge : 0.16603 * ((A : ℝ) * Real.log A - A) ≤
          0.13283 * ((logWeight k : ℝ) / k) * ((A : ℝ) * Real.log A - A) := by nlinarith only [hlw_r, hAlogA_nn]
      have hlw_le : (logWeight k : ℝ) ≤ 1.94 * Real.log A := by
        have : 3 * (logWeight k : ℝ) = 4 * k := by exact_mod_cast hlw_eq
        linarith only [this, hk_le_145]
      have hsw_le : (sumW k : ℝ) ≤ 0.97 * Real.log A := by
        have := (sumW_bounds k).1 hm (by omega)
        have h_sw_r : 3 * (sumW k : ℝ) ≤ 2 * k := by exact_mod_cast (by omega : 3 * sumW k ≤ 2 * k)
        linarith only [h_sw_r, hk_le_145]
      have hsw_k : (sumW k : ℝ) * k ≤ 1.41 * (Real.log A) ^ 2 := by nlinarith only [hsw_le, hk_le_145, hlogA_nn, hk_pos]
      have h3' : 5.45 * (Real.log A) ^ 2 + 49.2 * Real.log A ≤
          5.45 * (0.072 * s + 3.8 * q + 51) + 49.2 * (4 * q / 15 + 7.1) := by
        nlinarith only [hlog_sq_le, hlogA_bound]
      have hnet : 0.16603 * ((A : ℝ) * Real.log A) ≤ 1.275 * (A : ℝ) + 950 := by
        linarith only [h_lhs_main, h_lhs_ge, hps_le, habel, h0817, hlw_le, hsw_le, hsw_k, hs_A, h3', h5']
      have hmul : 0.16603 * 11.42 * (A : ℝ) < 0.16603 * ((A : ℝ) * Real.log A) := by nlinarith only [hlog_gt, hA_pos]
      linarith only [hmul, hnet, hA_gt]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at habel
      have hlw_eq := (logWeight_eq_mod k).2.2.1 hm (by omega)
      have hlw_r : (logWeight k : ℝ) / k ≥ 5 / 4 := by
        rw [ge_iff_le, le_div_iff₀ hk_pos]
        have h_eq : 3 * logWeight k + 4 = 4 * k := by omega
        have : 3 * (logWeight k : ℝ) + 4 = 4 * k := by exact_mod_cast h_eq
        linarith only [this, hk_r16]
      have h_lhs_ge : 0.16603 * ((A : ℝ) * Real.log A - A) ≤
          0.13283 * ((logWeight k : ℝ) / k) * ((A : ℝ) * Real.log A - A) := by nlinarith only [hlw_r, hAlogA_nn]
      have hlw_le : (logWeight k : ℝ) ≤ 1.94 * Real.log A := by
        have : 3 * (logWeight k : ℝ) ≤ 4 * k := by exact_mod_cast (by omega : 3 * logWeight k ≤ 4 * k)
        linarith only [this, hk_le_145]
      have hsw_le : (sumW k : ℝ) ≤ 0.97 * Real.log A := by
        have := (sumW_bounds k).2.1 hm (by omega)
        have h_sw_r : 3 * (sumW k : ℝ) ≤ 2 * k := by exact_mod_cast (by omega : 3 * sumW k ≤ 2 * k)
        linarith only [h_sw_r, hk_le_145]
      have hsw_k : (sumW k : ℝ) * k ≤ 1.41 * (Real.log A) ^ 2 := by nlinarith only [hsw_le, hk_le_145, hlogA_nn, hk_pos]
      have h3' : 5.45 * (Real.log A) ^ 2 + 49.2 * Real.log A ≤
          5.45 * (0.072 * s + 3.8 * q + 51) + 49.2 * (4 * q / 15 + 7.1) := by
        nlinarith only [hlog_sq_le, hlogA_bound]
      have hnet : 0.16603 * ((A : ℝ) * Real.log A) ≤ 1.275 * (A : ℝ) + 950 := by
        linarith only [h_lhs_main, h_lhs_ge, hps_le, habel, h0817, hlw_le, hsw_le, hsw_k, hs_A, h3', h5']
      have hmul : 0.16603 * 11.42 * (A : ℝ) < 0.16603 * ((A : ℝ) * Real.log A) := by nlinarith only [hlog_gt, hA_pos]
      linarith only [hmul, hnet, hA_gt]
    · rw [if_neg (by omega), if_neg (by omega), if_pos hm] at habel
      have hlw_eq := (logWeight_eq_mod k).2.2.2 hm (by omega)
      have hlw_r : (logWeight k : ℝ) / k ≥ 5 / 2 := by
        rw [ge_iff_le, le_div_iff₀ hk_pos]
        have h_eq : 3 * logWeight k + 4 = 8 * k := by omega
        have : 3 * (logWeight k : ℝ) + 4 = 8 * k := by exact_mod_cast h_eq
        linarith only [this, hk_r16]
      have h_lhs_ge : 0.33207 * ((A : ℝ) * Real.log A - A) ≤
          0.13283 * ((logWeight k : ℝ) / k) * ((A : ℝ) * Real.log A - A) := by nlinarith only [hlw_r, hAlogA_nn]
      have hlw_le : (logWeight k : ℝ) ≤ 3.87 * Real.log A := by
        have : 3 * (logWeight k : ℝ) ≤ 8 * k := by exact_mod_cast (by omega : 3 * logWeight k ≤ 8 * k)
        linarith only [this, hk_le_145]
      have hsw_le : (sumW k : ℝ) ≤ 1.94 * Real.log A + 2 := by
        have := (sumW_bounds k).2.2 hm (by omega)
        have h_sw_r : 3 * (sumW k : ℝ) ≤ 4 * k + 4 := by exact_mod_cast (by omega : 3 * sumW k ≤ 4 * k + 4)
        linarith only [h_sw_r, hk_le_145]
      have hsw_k : (sumW k : ℝ) * k ≤ 2.82 * (Real.log A) ^ 2 + 2.9 * Real.log A := by
        nlinarith only [hsw_le, hk_le_145, hlogA_nn, hk_pos]
      have h3' : 11.2 * (Real.log A) ^ 2 + 105 * Real.log A ≤
          11.2 * (0.072 * s + 3.8 * q + 51) + 105 * (4 * q / 15 + 7.1) := by
        nlinarith only [hlog_sq_le, hlogA_bound]
      have hnet : 0.33207 * ((A : ℝ) * Real.log A) ≤ 2.700 * (A : ℝ) + 1900 := by
        linarith only [h_lhs_main, h_lhs_ge, hps_le, habel, h0817, hlw_le, hsw_le, hsw_k, hs_A, h3', h5']
      have hmul : 0.33207 * 11.42 * (A : ℝ) < 0.33207 * ((A : ℝ) * Real.log A) := by nlinarith only [hlog_gt, hA_pos]
      linarith only [hmul, hnet, hA_gt]

end SuranyiAsymptotic

namespace Suranyi

open Real

private lemma two_pow_mul_factorial_le (n : ℕ) : 2 ^ n * n.factorial ≤ (n + 1) ^ n := by
  have hsq : (2 ^ n * n.factorial) ^ 2 ≤ ((n + 1) ^ n) ^ 2 := by
    calc (2 ^ n * n.factorial) ^ 2
        = 4 ^ n * (n.factorial * n.factorial) := by
          rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul 2 2 n, show 2 ^ 2 = 4 by norm_num, sq]
      _ = ∏ i ∈ Finset.range n, 4 * ((i + 1) * (n - i)) := by
          have h1 : n.factorial = ∏ i ∈ Finset.range n, (i + 1) := by
            induction n with
            | zero => simp
            | succ m ih => rw [Nat.factorial_succ, Finset.prod_range_succ, ih]; ring
          have h2 : n.factorial = ∏ i ∈ Finset.range n, (n - i) := by
            rw [h1, ← Finset.prod_range_reflect (fun i => i + 1) n]
            refine Finset.prod_congr rfl fun i hi => ?_
            have hi' : i < n := Finset.mem_range.mp hi
            omega
          conv_lhs => rhs; arg 1; rw [h1]
          conv_lhs => rhs; arg 2; rw [h2]
          have h4 : 4 ^ n = ∏ _i ∈ Finset.range n, 4 := by simp
          rw [h4, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      _ ≤ ∏ _i ∈ Finset.range n, (n + 1) ^ 2 := by
          refine Finset.prod_le_prod' fun i hi => ?_
          have hi' : i < n := Finset.mem_range.mp hi
          have : (i + 1) + (n - i) = n + 1 := by omega
          nlinarith [sq_nonneg ((i + 1 : ℤ) - (n - i : ℤ))]
      _ = ((n + 1) ^ n) ^ 2 := by
          rw [Finset.prod_const, Finset.card_range, ← pow_mul, ← pow_mul, mul_comm 2 n]
  exact (Nat.pow_le_pow_iff_left (by norm_num : 2 ≠ 0)).mp hsq

private lemma v2_suranyi_ineq {A B C : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) (hBC : B + 2 ≤ C)
    (hEq : A.factorial * B.factorial = C.factorial) :
    A ≤ (C - B) + Nat.log 2 B + (Nat.digits 2 A).sum := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hval : padicValNat 2 A.factorial + padicValNat 2 B.factorial = padicValNat 2 C.factorial := by
    rw [← padicValNat.mul (Nat.factorial_ne_zero A) (Nat.factorial_ne_zero B), hEq]
  have hleg : ∀ m : ℕ, padicValNat 2 m.factorial = m - (Nat.digits 2 m).sum := fun m => by
    have h := sub_one_mul_padicValNat_factorial (p := 2) m
    simpa only [Nat.reduceSub, one_mul] using h
  rw [hleg A, hleg B, hleg C] at hval
  have hC0 : C ≠ 0 := by omega
  have hnil : (Nat.digits 2 C) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hC0
  have hsC : 1 ≤ (Nat.digits 2 C).sum := by
    exact List.sum_pos_iff_exists_pos_nat.mpr
      ⟨_, List.getLast_mem hnil, Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 2 hC0)⟩
  have hsB : (Nat.digits 2 B).sum ≤ Nat.log 2 B + 1 := by
    have hle : ∀ d ∈ Nat.digits 2 B, d ≤ 1 := fun d hd =>
      Nat.lt_succ_iff.mp (Nat.digits_lt_base (by norm_num) hd)
    have hsum : (Nat.digits 2 B).sum ≤ (Nat.digits 2 B).length := by
      simpa using List.sum_le_sum (fun d hd => hle d hd)
    by_cases hB0 : B = 0
    · subst hB0; simp
    · rw [Nat.length_digits 2 B (by norm_num) hB0] at hsum; exact hsum
  have hsA : (Nat.digits 2 A).sum ≤ A := Nat.digit_sum_le 2 A
  have hsB_le : (Nat.digits 2 B).sum ≤ B := Nat.digit_sum_le 2 B
  have hsC_le : (Nat.digits 2 C).sum ≤ C := Nat.digit_sum_le 2 C
  omega

private lemma factorial_add (B k : ℕ) :
    (B + k).factorial = B.factorial * ∏ i ∈ Finset.range k, (B + 1 + i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Nat.factorial_succ, Finset.prod_range_succ, ih]
    ring

private lemma succ_pow_le_factorial_of_mul {A B C : ℕ} (hBC : B ≤ C)
    (hEq : A.factorial * B.factorial = C.factorial) :
    (B + 1) ^ (C - B) ≤ A.factorial := by
  have hprod : C.factorial = B.factorial * ∏ i ∈ Finset.range (C - B), (B + 1 + i) := by
    nth_rw 1 [← Nat.add_sub_of_le hBC]
    exact factorial_add B (C - B)
  have hB0 : 0 < B.factorial := Nat.factorial_pos B
  have hAeq : A.factorial = ∏ i ∈ Finset.range (C - B), (B + 1 + i) := by
    rw [hprod, mul_comm A.factorial B.factorial] at hEq
    exact Nat.eq_of_mul_eq_mul_left hB0 hEq
  rw [hAeq]
  calc (B + 1) ^ (C - B)
      = ∏ _i ∈ Finset.range (C - B), (B + 1) := by rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ i ∈ Finset.range (C - B), (B + 1 + i) := by
      refine Finset.prod_le_prod' fun i _ => Nat.le_add_right _ _

lemma k_bound_of_v2_le_100000 {A B C : ℕ} (hA : 700 ≤ A) (hA_le : A ≤ 100000)
    (hAB : A ≤ B) (hBC : B + 2 ≤ C) (hEq : A.factorial * B.factorial = C.factorial) :
    C - B ≤ 15 := by
  by_contra hk16
  push Not at hk16
  set k := C - B
  have hk_ge : 16 ≤ k := hk16
  have hv2 := v2_suranyi_ineq (by omega) hAB hBC hEq
  have hsA : (Nat.digits 2 A).sum ≤ 17 := by
    have hle : ∀ d ∈ Nat.digits 2 A, d ≤ 1 := fun d hd =>
      Nat.lt_succ_iff.mp (Nat.digits_lt_base (by norm_num) hd)
    have hsum : (Nat.digits 2 A).sum ≤ (Nat.digits 2 A).length := by
      simpa using List.sum_le_sum (fun d hd => hle d hd)
    rw [Nat.length_digits 2 A (by norm_num) (by omega)] at hsum
    have hlogA : Nat.log 2 A < 17 := by
      rw [Nat.log_lt_iff_lt_pow (by norm_num) (by omega)]
      omega
    omega
  have hlogB_lo : A ≤ k + Nat.log 2 B + 17 := by omega
  have hpow : (B + 1) ^ k ≤ A.factorial := succ_pow_le_factorial_of_mul (by omega) hEq
  have h2pow : 2 ^ A * (B + 1) ^ k ≤ (A + 1) ^ A :=
    (Nat.mul_le_mul_left (2 ^ A) hpow).trans (two_pow_mul_factorial_le A)
  -- Upper bound `(A + 1)^8 < 2^133` (since `A ≤ 100000`)
  have hA8 : (A + 1) ^ 8 < 2 ^ 133 := by
    have : A + 1 ≤ 100001 := by omega
    calc (A + 1) ^ 8 ≤ 100001 ^ 8 := Nat.pow_le_pow_left this 8
      _ < 2 ^ 133 := by norm_num
  -- First bound `k` from above: `2^A * (A + 1)^k ≤ (A + 1)^A` => `8*A < 133*(A - k)` => `133*k < 125*A`
  have hk_lt_A : k < A := by
    by_contra hkA
    push Not at hkA
    have h1 : (A + 1) ^ A ≤ (A + 1) ^ k := Nat.pow_le_pow_right (by omega) hkA
    have h2 : (A + 1) ^ k ≤ (B + 1) ^ k := Nat.pow_le_pow_left (by omega) k
    have h3 : 2 ^ A * (A + 1) ^ A ≤ 1 * (A + 1) ^ A := by
      rw [one_mul]
      exact (Nat.mul_le_mul_left (2 ^ A) (h1.trans h2)).trans h2pow
    have h2A : 2 ^ A ≤ 1 := Nat.le_of_mul_le_mul_right h3 (by positivity)
    have : 2 ≤ 2 ^ A := Nat.le_self_pow (by omega) 2
    omega
  have hk_hi : 133 * k < 125 * A := by
    have h1 : 2 ^ A * (A + 1) ^ k ≤ (A + 1) ^ A :=
      (Nat.mul_le_mul_left (2 ^ A) (Nat.pow_le_pow_left (by omega) k)).trans h2pow
    have h2 : 2 ^ A ≤ (A + 1) ^ (A - k) := by
      have hmul : 2 ^ A * (A + 1) ^ k ≤ (A + 1) ^ (A - k) * (A + 1) ^ k := by
        rwa [← pow_add, Nat.sub_add_cancel hk_lt_A.le]
      exact Nat.le_of_mul_le_mul_right hmul (by positivity)
    have h3 : (2 ^ 8) ^ A < (2 ^ 133) ^ (A - k) := by
      calc (2 ^ 8) ^ A = (2 ^ A) ^ 8 := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ ((A + 1) ^ (A - k)) ^ 8 := Nat.pow_le_pow_left h2 8
        _ = ((A + 1) ^ 8) ^ (A - k) := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ < (2 ^ 133) ^ (A - k) := Nat.pow_lt_pow_left hA8 (by omega)
    rw [← pow_mul, ← pow_mul] at h3
    have hlt : 8 * A < 133 * (A - k) := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h3
    omega
  have hk0 : k ≠ 0 := by omega
  have hmain : 8 * k * (A - k - 17) < 125 * A := by
    have h2B : 2 ^ (Nat.log 2 B) ≤ B := Nat.pow_log_le_self 2 (by omega)
    have h1 : 2 ^ (A + k * Nat.log 2 B) < 2 ^ A * (B + 1) ^ k := by
      rw [pow_add, mul_comm k (Nat.log 2 B), pow_mul]
      exact Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_left (Nat.lt_succ_of_le h2B) hk0) (by positivity)
    have h2 : (2 ^ 8) ^ (A + k * Nat.log 2 B) < (2 ^ 133) ^ A := by
      calc (2 ^ 8) ^ (A + k * Nat.log 2 B)
          = (2 ^ (A + k * Nat.log 2 B)) ^ 8 := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ < (2 ^ A * (B + 1) ^ k) ^ 8 := Nat.pow_lt_pow_left h1 (by norm_num)
        _ ≤ ((A + 1) ^ A) ^ 8 := Nat.pow_le_pow_left h2pow 8
        _ = ((A + 1) ^ 8) ^ A := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ < (2 ^ 133) ^ A := Nat.pow_lt_pow_left hA8 (by omega)
    rw [← pow_mul, ← pow_mul] at h2
    have hlt : 8 * (A + k * Nat.log 2 B) < 133 * A :=
      (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2
    have hlogB_ge : A - k - 17 ≤ Nat.log 2 B := by omega
    have hmul : 8 * k * (A - k - 17) ≤ 8 * (k * Nat.log 2 B) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left k hlogB_ge)
    linarith
  by_cases hA_small : A < 1410
  · have hA_lt11 : (A + 1) ^ 8 < 2 ^ 84 :=
      (Nat.pow_le_pow_left (by omega : A + 1 ≤ 1410) 8).trans_lt (by norm_num)
    have h2B : 2 ^ (Nat.log 2 B) ≤ B := Nat.pow_log_le_self 2 (by omega)
    have h1 : 2 ^ (A + k * Nat.log 2 B) < 2 ^ A * (B + 1) ^ k := by
      rw [pow_add, mul_comm k (Nat.log 2 B), pow_mul]
      exact Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_left (Nat.lt_succ_of_le h2B) hk0) (by positivity)
    have h2 : (2 ^ 8) ^ (A + k * Nat.log 2 B) < (2 ^ 84) ^ A := by
      calc (2 ^ 8) ^ (A + k * Nat.log 2 B)
          = (2 ^ (A + k * Nat.log 2 B)) ^ 8 := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ < (2 ^ A * (B + 1) ^ k) ^ 8 := Nat.pow_lt_pow_left h1 (by norm_num)
        _ ≤ ((A + 1) ^ A) ^ 8 := Nat.pow_le_pow_left h2pow 8
        _ = ((A + 1) ^ 8) ^ A := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ < (2 ^ 84) ^ A := Nat.pow_lt_pow_left hA_lt11 (by omega)
    rw [← pow_mul, ← pow_mul] at h2
    have hlt : 8 * (A + k * Nat.log 2 B) < 84 * A :=
      (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2
    have hlogB_ge : A - k - 17 ≤ Nat.log 2 B := by omega
    have hmul : 8 * k * (A - k - 17) ≤ 8 * (k * Nat.log 2 B) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left k hlogB_ge)
    have hmain2 : 8 * k * (A - k - 17) < 76 * A := by linarith
    have hk_hi2 : 84 * k < 76 * A := by
      have h1' : 2 ^ A * (A + 1) ^ k ≤ (A + 1) ^ A :=
        (Nat.mul_le_mul_left (2 ^ A) (Nat.pow_le_pow_left (by omega) k)).trans h2pow
      have h2' : 2 ^ A ≤ (A + 1) ^ (A - k) := by
        have hmul' : 2 ^ A * (A + 1) ^ k ≤ (A + 1) ^ (A - k) * (A + 1) ^ k := by
          rwa [← pow_add, Nat.sub_add_cancel hk_lt_A.le]
        exact Nat.le_of_mul_le_mul_right hmul' (by positivity)
      have h3' : (2 ^ 8) ^ A < (2 ^ 84) ^ (A - k) := by
        calc (2 ^ 8) ^ A = (2 ^ A) ^ 8 := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ ≤ ((A + 1) ^ (A - k)) ^ 8 := Nat.pow_le_pow_left h2' 8
          _ = ((A + 1) ^ 8) ^ (A - k) := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ < (2 ^ 84) ^ (A - k) := Nat.pow_lt_pow_left hA_lt11 (by omega)
      rw [← pow_mul, ← pow_mul] at h3'
      have hlt' : 8 * A < 84 * (A - k) := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h3'
      omega
    have hk_bound1 : k ≤ A := hk_lt_A.le
    have hk_bound2 : 17 ≤ A - k := by omega
    zify at hk_ge hA hk_hi2 hmain2
    rw [Nat.cast_sub hk_bound2, Nat.cast_sub hk_bound1] at hmain2
    have hconv : (0 : ℤ) ≤ ((k : ℤ) - 16) * (76 * (A : ℤ) - 84 * (k : ℤ)) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hconv]
  · have hk_bound1 : k ≤ A := hk_lt_A.le
    have hk_bound2 : 17 ≤ A - k := by omega
    zify at hk_ge hA_small hk_hi hmain
    rw [Nat.cast_sub hk_bound2, Nat.cast_sub hk_bound1] at hmain
    have hconv : (0 : ℤ) ≤ ((k : ℤ) - 16) * (125 * (A : ℤ) - 133 * (k : ℤ)) :=
      mul_nonneg (by linarith) (by linarith)
    have hlin : (0 : ℤ) ≤ (64 * (A : ℤ) - 35112) * ((k : ℤ) - 16) :=
      mul_nonneg (by linarith) (by linarith)
    ring_nf at hconv hlin hmain
    linarith [hconv, hlin]

private lemma pow_four_lt_two_pow {m : ℕ} (hm : 17 ≤ m) : m ^ 4 < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : (k + 1) ^ 4 < 2 * k ^ 4 := by
      have : (k : ℤ) ≥ 17 := by omega
      zify
      nlinarith [sq_nonneg ((k : ℤ) - 17)]
    calc (k + 1) ^ 4 < 2 * k ^ 4 := h1
      _ < 2 * 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by rw [pow_succ']

lemma k_bound_of_v2_gt_100000 {A B C : ℕ} (hA : 100000 < A)
    (hAB : A ≤ B) (hBC : B + 2 ≤ C) (hEq : A.factorial * B.factorial = C.factorial) :
    ((C - B : ℕ) : ℝ) < 1.004 * (Real.log A / Real.log 2) := by
  by_contra hk_ge
  push Not at hk_ge
  set k := C - B
  have hk_pos : 0 < k := by omega
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set L₀ : ℝ := Real.log A / Real.log 2
  set L : ℝ := Real.log ((A : ℝ) + 1) / Real.log 2
  have hL₀_gt : 16.6 < L₀ := by
    have h2 : (2 : ℝ) ^ (16.6 : ℝ) < A := by
      have h1 : (2 : ℝ) ^ (16.6 : ℝ) < (2 : ℝ) ^ (16.61 : ℝ) := by
        apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
      have h2' : (2 : ℝ) ^ (16.6 : ℝ) < 100000 := by
        have h10 : ((2 : ℝ) ^ (16.6 : ℝ)) ^ (5 : ℕ) = (2 : ℝ) ^ (83 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        have hlt : ((2 : ℝ) ^ (16.6 : ℝ)) ^ (5 : ℕ) < (100000 : ℝ) ^ (5 : ℕ) := by
          rw [h10]; norm_num
        exact lt_of_pow_lt_pow_left₀ 5 (by norm_num) hlt
      exact h2'.trans (by exact_mod_cast hA)
    rw [lt_div_iff₀ hlog2_pos]
    have hlog := Real.log_lt_log (by positivity) h2
    rwa [Real.log_rpow (by norm_num)] at hlog
  have hL_lt : L < L₀ + 0.00002 := by
    have h1 : Real.log ((A : ℝ) + 1) - Real.log A = Real.log (1 + 1 / (A : ℝ)) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1; field_simp
    have h2 : Real.log (1 + 1 / (A : ℝ)) ≤ 1 / (A : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (A : ℝ) by positivity)]
    have h3 : 1 / (A : ℝ) < 0.00001 := by
      rw [div_lt_iff₀ (by positivity)]
      have : (100000 : ℝ) < A := by exact_mod_cast hA
      linarith
    have h4 : 0.00001 < 0.00002 * Real.log 2 := by
      have : 0.69 < Real.log 2 := by linarith [Real.log_two_gt_d9]
      linarith
    have hsub : L - L₀ = Real.log (1 + 1 / (A : ℝ)) / Real.log 2 := by
      dsimp [L, L₀]; rw [← sub_div, h1]
    rw [← sub_lt_iff_lt_add', hsub, div_lt_iff₀ hlog2_pos]
    linarith
  have hL_gt : 16.6 < L := by
    have : L₀ < L := by
      dsimp [L, L₀]
      gcongr; linarith
    linarith
  have hpow : (B + 1) ^ k ≤ A.factorial := succ_pow_le_factorial_of_mul (by omega) hEq
  have h2pow : 2 ^ A * (B + 1) ^ k ≤ (A + 1) ^ A :=
    (Nat.mul_le_mul_left (2 ^ A) hpow).trans (two_pow_mul_factorial_le A)
  have hk_lt_A : k < A := by
    by_contra hkA
    push Not at hkA
    have h1 : (A + 1) ^ A ≤ (A + 1) ^ k := Nat.pow_le_pow_right (by omega) hkA
    have h2 : (A + 1) ^ k ≤ (B + 1) ^ k := Nat.pow_le_pow_left (by omega) k
    have h3 : 2 ^ A * (A + 1) ^ A ≤ 1 * (A + 1) ^ A := by
      rw [one_mul]
      exact (Nat.mul_le_mul_left (2 ^ A) (h1.trans h2)).trans h2pow
    have h2A : 2 ^ A ≤ 1 := Nat.le_of_mul_le_mul_right h3 (by positivity)
    have : 2 ≤ 2 ^ A := Nat.le_self_pow (by omega) 2
    omega
  -- `k ≤ A - A / L`
  have hk_upper : (k : ℝ) ≤ (A : ℝ) - (A : ℝ) / L := by
    have h1 : 2 ^ A * (A + 1) ^ k ≤ (A + 1) ^ A :=
      (Nat.mul_le_mul_left (2 ^ A) (Nat.pow_le_pow_left (by omega) k)).trans h2pow
    have h1r : ((2 : ℝ) ^ A) * ((A : ℝ) + 1) ^ k ≤ ((A : ℝ) + 1) ^ A := by exact_mod_cast h1
    have hlog := Real.log_le_log (by positivity) h1r
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hlog
    have hdiv : (A : ℝ) + (k : ℝ) * L ≤ (A : ℝ) * L := by
      have h' := div_le_div_of_nonneg_right hlog hlog2_pos.le
      simp only [L, add_div, mul_div_assoc, div_self hlog2_pos.ne', mul_one] at h' ⊢
      exact h'
    have hdiv2 : (A : ℝ) / L ≤ (A : ℝ) - (k : ℝ) := (div_le_iff₀ (by linarith)).mpr (by linarith)
    linarith
  -- `k * (A - k - L₀ - 1) < A * (L - 1)`
  have hmain : (k : ℝ) * ((A : ℝ) - (k : ℝ) - L₀ - 1) < (A : ℝ) * (L - 1) := by
    have hv2 := v2_suranyi_ineq (by omega) hAB hBC hEq
    have hsA : ((Nat.digits 2 A).sum : ℝ) ≤ L₀ + 1 := by
      have hle : ∀ d ∈ Nat.digits 2 A, d ≤ 1 := fun d hd =>
        Nat.lt_succ_iff.mp (Nat.digits_lt_base (by norm_num) hd)
      have hsum : (Nat.digits 2 A).sum ≤ (Nat.digits 2 A).length := by
        simpa using List.sum_le_sum (fun d hd => hle d hd)
      rw [Nat.length_digits 2 A (by norm_num) (by omega)] at hsum
      have h2m : (2 : ℝ) ^ (Nat.log 2 A) ≤ A := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hlog_le : (Nat.log 2 A : ℝ) ≤ L₀ := by
        rw [le_div_iff₀ hlog2_pos]
        have := Real.log_le_log (by positivity) h2m
        rwa [Real.log_pow] at this
      have hsumr : ((Nat.digits 2 A).sum : ℝ) ≤ (Nat.log 2 A : ℝ) + 1 := by exact_mod_cast hsum
      linarith
    have h2B : 2 ^ (Nat.log 2 B) ≤ B := Nat.pow_log_le_self 2 (by omega)
    have h1 : 2 ^ (A + k * Nat.log 2 B) < 2 ^ A * (B + 1) ^ k := by
      rw [pow_add, mul_comm k (Nat.log 2 B), pow_mul]
      exact Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_left (Nat.lt_succ_of_le h2B) hk_pos.ne') (by positivity)
    have hlt_nat : 2 ^ (A + k * Nat.log 2 B) < (A + 1) ^ A := h1.trans_le h2pow
    have hlt_r : ((2 : ℝ) ^ (A + k * Nat.log 2 B)) < ((A : ℝ) + 1) ^ A := by exact_mod_cast hlt_nat
    have hlog := Real.log_lt_log (by positivity) hlt_r
    rw [Real.log_pow, Real.log_pow] at hlog
    have hdiv : (A : ℝ) + (k : ℝ) * (Nat.log 2 B : ℝ) < (A : ℝ) * L := by
      have h' := div_lt_div_of_pos_right hlog hlog2_pos
      simp only [mul_div_assoc, div_self hlog2_pos.ne', mul_one] at h'
      push_cast at h'
      exact h'
    have hv2r : (A : ℝ) ≤ (k : ℝ) + (Nat.log 2 B : ℝ) + ((Nat.digits 2 A).sum : ℝ) := by
      exact_mod_cast hv2
    have hlogB_ge : (A : ℝ) - (k : ℝ) - L₀ - 1 ≤ (Nat.log 2 B : ℝ) := by linarith
    have hmul : (k : ℝ) * ((A : ℝ) - (k : ℝ) - L₀ - 1) ≤ (k : ℝ) * (Nat.log 2 B : ℝ) :=
      mul_le_mul_of_nonneg_left hlogB_ge (by positivity)
    linarith
  -- Bound `L₀^2 < 0.007 * A`
  have hL₀_sq : L₀ ^ 2 < 0.007 * (A : ℝ) := by
    by_cases hm : Nat.log 2 A < 26
    · have hL₀_lt : L₀ < 26 := by
        have hlt : A < 2 ^ 26 := (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mp hm
        have hltr : (A : ℝ) < (2 : ℝ) ^ (26 : ℕ) := by exact_mod_cast hlt
        rw [div_lt_iff₀ hlog2_pos]
        have := Real.log_lt_log (by positivity) hltr
        rwa [Real.log_pow] at this
      have hAr : (100000 : ℝ) < A := by exact_mod_cast hA
      nlinarith
    · push Not at hm
      set m := Nat.log 2 A
      have hm4 : (m + 1) ^ 4 < 2 ^ (m + 1) := pow_four_lt_two_pow (by omega)
      have h2m : 2 ^ m ≤ A := Nat.pow_log_le_self 2 (by omega)
      have hm4A : ((m + 1 : ℝ)) ^ 4 < 2 * (A : ℝ) := by
        have : (m + 1) ^ 4 < 2 * A := hm4.trans_le (by rw [pow_succ']; omega)
        exact_mod_cast this
      have hL₀_lt : L₀ < (m : ℝ) + 1 := by
        have hlt : A < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) A
        have hltr : (A : ℝ) < (2 : ℝ) ^ (m + 1) := by exact_mod_cast hlt
        rw [div_lt_iff₀ hlog2_pos]
        have := Real.log_lt_log (by positivity) hltr
        simpa [Real.log_pow] using this
      have hpow4 : L₀ ^ 4 < 2 * (A : ℝ) := by
        calc L₀ ^ 4 < ((m : ℝ) + 1) ^ 4 := by gcongr
          _ < 2 * (A : ℝ) := hm4A
      have hL₀_ge26 : (26 : ℝ) ≤ L₀ := by
        have h2m' : (2 : ℝ) ^ (26 : ℕ) ≤ A := by
          exact_mod_cast (Nat.pow_le_pow_right (by norm_num : 0 < 2) hm).trans h2m
        rw [le_div_iff₀ hlog2_pos]
        have := Real.log_le_log (by positivity) h2m'
        rwa [Real.log_pow] at this
      nlinarith [sq_nonneg L₀, show (26 : ℝ) ^ 2 ≤ L₀ ^ 2 by nlinarith]
  -- Combine `hconv : 0 ≤ (k - 1.004 * L₀) * (A - A / L - k)` with `hmain`!
  have hL_pos : 0 < L := by linarith
  have hconv : (0 : ℝ) ≤ ((k : ℝ) - 1.004 * L₀) * ((A : ℝ) - (A : ℝ) / L - (k : ℝ)) :=
    mul_nonneg (by linarith) (by linarith)
  have hA_gt : (100000 : ℝ) < A := by exact_mod_cast hA
  have hdiff1 : (0 : ℝ) ≤ ((A : ℝ) / L - 2.004 * L₀ - 1) * ((k : ℝ) - 1.004 * L₀) := by
    refine mul_nonneg ?_ (by linarith)
    have hdiv_lt : (2.004 * L₀ + 1) * L < (A : ℝ) := by
      have : 16.6 * L₀ < 0.007 * (A : ℝ) := by nlinarith
      nlinarith [hL_lt, hL₀_sq]
    have : 2.004 * L₀ + 1 ≤ (A : ℝ) / L := (le_div_iff₀ hL_pos).mpr hdiv_lt.le
    linarith
  have hmul_L := mul_nonneg hL_pos.le hconv
  have hmain_L := mul_lt_mul_of_pos_left hmain hL_pos
  have hdiff_L := mul_nonneg hL_pos.le hdiff1
  field_simp [hL_pos.ne'] at hmul_L hdiff_L
  ring_nf at hmul_L hmain_L hdiff_L
  nlinarith [hL_lt, hL₀_gt, hL₀_sq]

end Suranyi

namespace SuranyiSieve

def popcount7 (n : Nat) : Nat :=
  (n % 2) + ((n / 2) % 2) + ((n / 4) % 2) + ((n / 8) % 2) +
  ((n / 16) % 2) + ((n / 32) % 2) + ((n / 64) % 2)

def log2_128 (n : Nat) : Nat :=
  if n < 2 then 0
  else if n < 4 then 1
  else if n < 8 then 2
  else if n < 16 then 3
  else if n < 32 then 4
  else if n < 64 then 5
  else 6

def prodConsecTR (B : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc => prodConsecTR (B + 1) k (acc * (B + 1))

def factTR : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => factTR n (acc * (n + 1))

def smallALCheckRange (a_lo count maxL : Nat) (checkB : Bool) : Bool :=
  (List.range count).all fun i =>
    let A := i + a_lo
    let s2 := popcount7 A
    let lmin := log2_128 A
    let fact := factTR A 1
    (List.range (A + 1)).all fun k =>
      if k < 16 then true
      else if fact < (A + 1) ^ k then true
      else
        (List.range (maxL + 1)).all fun L =>
          if L < lmin then true
          else if !(A ≤ k + L + s2) then true
          else if !(2 ^ (k * L) < fact) then true
          else
            checkB && (L ≤ 5) && (List.range 64).all fun B =>
              if B < A then true
              else fact != prodConsecTR B k 1

theorem smallALCheck_lo_ok : smallALCheckRange 2 30 7 true = true := by decide +kernel
theorem smallALCheck_mid_ok : smallALCheckRange 32 48 13 false = true := by decide +kernel
theorem smallALCheck_hi_ok : smallALCheckRange 80 48 13 false = true := by decide +kernel

end SuranyiSieve

namespace Suranyi
open Real
private lemma factTR_eq (n acc : ℕ) :
    SuranyiSieve.factTR n acc = acc * n.factorial := by
  induction n generalizing acc with
  | zero => simp [SuranyiSieve.factTR]
  | succ n ih =>
    rw [SuranyiSieve.factTR, ih, Nat.factorial_succ]
    ring

private lemma prodConsecTR_eq (B k acc : ℕ) :
    SuranyiSieve.prodConsecTR B k acc = acc * ∏ j ∈ Finset.range k, (B + 1 + j) := by
  induction k generalizing B acc with
  | zero => simp [SuranyiSieve.prodConsecTR]
  | succ k ih =>
    rw [SuranyiSieve.prodConsecTR, ih, Finset.prod_range_succ']
    have hprod : (∏ x ∈ Finset.range k, (B + 1 + 1 + x)) = ∏ x ∈ Finset.range k, (B + 1 + (x + 1)) :=
      Finset.prod_congr rfl fun x _ => by omega
    rw [hprod]
    ring

private lemma sum_digits_two_eq_popcount7 : ∀ n : ℕ, n < 128 →
    (Nat.digits 2 n).sum = SuranyiSieve.popcount7 n := by
  have hstep : ∀ m, (Nat.digits 2 m).sum = m % 2 + (Nat.digits 2 (m / 2)).sum := by
    intro m
    by_cases hm : m = 0
    · subst hm; simp
    · rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hm), List.sum_cons]
  intro n hn
  have h1 : (Nat.digits 2 n).sum = n % 2 + (Nat.digits 2 (n / 2)).sum := hstep n
  have h2 : (Nat.digits 2 (n / 2)).sum = (n / 2) % 2 + (Nat.digits 2 (n / 4)).sum := by
    rw [hstep (n / 2), show n / 2 / 2 = n / 4 by omega]
  have h3 : (Nat.digits 2 (n / 4)).sum = (n / 4) % 2 + (Nat.digits 2 (n / 8)).sum := by
    rw [hstep (n / 4), show n / 4 / 2 = n / 8 by omega]
  have h4 : (Nat.digits 2 (n / 8)).sum = (n / 8) % 2 + (Nat.digits 2 (n / 16)).sum := by
    rw [hstep (n / 8), show n / 8 / 2 = n / 16 by omega]
  have h5 : (Nat.digits 2 (n / 16)).sum = (n / 16) % 2 + (Nat.digits 2 (n / 32)).sum := by
    rw [hstep (n / 16), show n / 16 / 2 = n / 32 by omega]
  have h6 : (Nat.digits 2 (n / 32)).sum = (n / 32) % 2 + (Nat.digits 2 (n / 64)).sum := by
    rw [hstep (n / 32), show n / 32 / 2 = n / 64 by omega]
  have h7 : (Nat.digits 2 (n / 64)).sum = (n / 64) % 2 := by
    rw [hstep (n / 64), show n / 64 / 2 = 0 by omega, Nat.digits_zero, List.sum_nil, add_zero]
  rw [h1, h2, h3, h4, h5, h6, h7, SuranyiSieve.popcount7]
  ring

private lemma log2_128_eq {n : ℕ} (hn : 2 ≤ n) (hn128 : n < 128) :
    SuranyiSieve.log2_128 n = Nat.log 2 n := by
  symm
  rw [Nat.log_eq_iff (by omega)]
  unfold SuranyiSieve.log2_128
  split_ifs <;> omega

private lemma k_bound_lt_128 {A B C : ℕ} (hA : 2 ≤ A) (hA_lt : A < 128)
    (hAB : A ≤ B) (hBC : B + 2 ≤ C) (hEq : A.factorial * B.factorial = C.factorial) :
    C - B ≤ 15 := by
  by_contra hk16
  push Not at hk16
  set k := C - B
  have hk_ge : 16 ≤ k := hk16
  have hv2 := v2_suranyi_ineq (by omega) hAB hBC hEq
  have hpow : (B + 1) ^ k ≤ A.factorial := succ_pow_le_factorial_of_mul (by omega) hEq
  have hk_le_A : k ≤ A := by
    by_contra hkA
    push Not at hkA
    have h1 : (A + 1) ^ (A + 1) ≤ (A + 1) ^ k := Nat.pow_le_pow_right (by omega) hkA
    have h2 : (A + 1) ^ k ≤ (B + 1) ^ k := Nat.pow_le_pow_left (by omega) k
    have h3 : A.factorial ≤ A ^ A := Nat.factorial_le_pow A
    have h4 : A ^ A < (A + 1) ^ (A + 1) := by
      calc A ^ A < (A + 1) ^ A := Nat.pow_lt_pow_left (by omega) (by omega)
        _ ≤ (A + 1) ^ (A + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hApow : (A + 1) ^ k ≤ A.factorial :=
    (Nat.pow_le_pow_left (by omega) k).trans hpow
  set L := Nat.log 2 B
  have hL_lo : Nat.log 2 A ≤ L := Nat.log_mono_right hAB
  have hL_pow : 2 ^ (k * L) < A.factorial := by
    have h2B : 2 ^ L ≤ B := Nat.pow_log_le_self 2 (by omega)
    calc 2 ^ (k * L) = (2 ^ L) ^ k := by rw [mul_comm, pow_mul]
      _ < (B + 1) ^ k := Nat.pow_lt_pow_left (Nat.lt_succ_of_le h2B) (by omega)
      _ ≤ A.factorial := hpow
  have hprod : A.factorial = ∏ j ∈ Finset.range k, (B + 1 + j) := by
    have h1 : C.factorial = B.factorial * ∏ j ∈ Finset.range k, (B + 1 + j) := by
      nth_rw 1 [← Nat.add_sub_of_le (by omega : B ≤ C)]
      exact factorial_add B k
    rw [h1, mul_comm A.factorial B.factorial] at hEq
    exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos B) hEq
  have hs2 : (Nat.digits 2 A).sum = SuranyiSieve.popcount7 A := sum_digits_two_eq_popcount7 A hA_lt
  have hlmin : Nat.log 2 A = SuranyiSieve.log2_128 A := (log2_128_eq hA hA_lt).symm
  have hfact : SuranyiSieve.factTR A 1 = A.factorial := by simp [factTR_eq]
  by_cases hA32 : A < 32
  · have hL_hi : L ≤ 7 := by
      by_contra hL8
      push Not at hL8
      have h1 : 2 ^ (16 * 8) ≤ 2 ^ (k * L) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul hk_ge (by omega))
      have h2 : A.factorial ≤ (31 : ℕ).factorial := Nat.factorial_le (by omega)
      have h3 : (31 : ℕ).factorial < 2 ^ (16 * 8) := by decide
      exact absurd (h1.trans_lt (hL_pow.trans (h2.trans_lt h3))) (lt_irrefl _)
    have hchk := SuranyiSieve.smallALCheck_lo_ok
    simp only [SuranyiSieve.smallALCheckRange, List.all_eq_true, List.mem_range] at hchk
    have hA_chk := hchk (A - 2) (by omega)
    simp only [show A - 2 + 2 = A by omega, hfact] at hA_chk
    have hk_chk := hA_chk k (by omega)
    rw [if_neg (by omega), if_neg (by omega)] at hk_chk
    have hL_chk := (List.all_eq_true.mp hk_chk) L (List.mem_range.mpr (by omega))
    rw [if_neg (by rw [← hlmin]; omega),
        if_neg (by simp only [← hs2, Bool.not_eq_true', decide_eq_false_iff_not, not_not]; omega),
        if_neg (by simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not]; exact hL_pow)] at hL_chk
    simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at hL_chk
    have hB_lt : B < 64 := by
      have : B < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) B
      have : 2 ^ (L + 1) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hB_chk := (List.all_eq_true.mp hL_chk.2) B (List.mem_range.mpr hB_lt)
    rw [if_neg (by omega)] at hB_chk
    simp only [bne_iff_ne, ne_eq, prodConsecTR_eq, one_mul] at hB_chk
    exact hB_chk hprod
  · push Not at hA32
    have hL_hi : L ≤ 13 := by
      have h2pow : 2 ^ A * (B + 1) ^ k ≤ (A + 1) ^ A :=
        (Nat.mul_le_mul_left (2 ^ A) hpow).trans (two_pow_mul_factorial_le A)
      have h2B : 2 ^ L ≤ B := Nat.pow_log_le_self 2 (by omega)
      have h1 : 2 ^ (A + k * L) < (2 ^ 7) ^ A := by
        calc 2 ^ (A + k * L) = 2 ^ A * (2 ^ L) ^ k := by rw [pow_add, mul_comm k L, pow_mul]
          _ < 2 ^ A * (B + 1) ^ k := Nat.mul_lt_mul_of_pos_left
              (Nat.pow_lt_pow_left (Nat.lt_succ_of_le h2B) (by omega)) (by positivity)
          _ ≤ (A + 1) ^ A := h2pow
          _ ≤ (2 ^ 7) ^ A := Nat.pow_le_pow_left (by omega) A
      rw [← pow_mul] at h1
      have hLk : A + k * L < 7 * A := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h1
      have hsA7 : (Nat.digits 2 A).sum ≤ 7 := by
        have hpop : SuranyiSieve.popcount7 A ≤ 7 := by
          unfold SuranyiSieve.popcount7
          omega
        omega
      by_contra hL14
      push Not at hL14
      have h1z : (k : ℤ) * (L : ℤ) < 6 * (A : ℤ) := by exact_mod_cast (by omega : k * L < 6 * A)
      have h2z : (A : ℤ) ≤ (k : ℤ) + (L : ℤ) + 7 := by exact_mod_cast (by omega : A ≤ k + L + 7)
      have hLz : (14 : ℤ) ≤ (L : ℤ) := by exact_mod_cast hL14
      have hkz : (16 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk_ge
      nlinarith only [h1z, h2z, hLz, hkz]
    by_cases hA80 : A < 80
    · have hchk := SuranyiSieve.smallALCheck_mid_ok
      simp only [SuranyiSieve.smallALCheckRange, List.all_eq_true, List.mem_range] at hchk
      have hA_chk := hchk (A - 32) (by omega)
      simp only [show A - 32 + 32 = A by omega, hfact] at hA_chk
      have hk_chk := hA_chk k (by omega)
      rw [if_neg (by omega), if_neg (by omega)] at hk_chk
      have hL_chk := (List.all_eq_true.mp hk_chk) L (List.mem_range.mpr (by omega))
      rw [if_neg (by rw [← hlmin]; omega),
          if_neg (by simp only [← hs2, Bool.not_eq_true', decide_eq_false_iff_not, not_not]; omega),
          if_neg (by simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not]; exact hL_pow)] at hL_chk
      simp only [Bool.false_and] at hL_chk
      exact Bool.false_ne_true hL_chk
    · push Not at hA80
      have hchk := SuranyiSieve.smallALCheck_hi_ok
      simp only [SuranyiSieve.smallALCheckRange, List.all_eq_true, List.mem_range] at hchk
      have hA_chk := hchk (A - 80) (by omega)
      simp only [show A - 80 + 80 = A by omega, hfact] at hA_chk
      have hk_chk := hA_chk k (by omega)
      rw [if_neg (by omega), if_neg (by omega)] at hk_chk
      have hL_chk := (List.all_eq_true.mp hk_chk) L (List.mem_range.mpr (by omega))
      rw [if_neg (by rw [← hlmin]; omega),
          if_neg (by simp only [← hs2, Bool.not_eq_true', decide_eq_false_iff_not, not_not]; omega),
          if_neg (by simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not]; exact hL_pow)] at hL_chk
      simp only [Bool.false_and] at hL_chk
      exact Bool.false_ne_true hL_chk

private lemma k_bound_of_v2_lt_700 {A B C : ℕ} (hA : 2 ≤ A) (hA_lt : A < 700)
    (hAB : A ≤ B) (hBC : B + 2 ≤ C) (hEq : A.factorial * B.factorial = C.factorial) :
    C - B ≤ 15 := by
  by_cases h128 : A < 128
  · exact k_bound_lt_128 hA h128 hAB hBC hEq
  · push Not at h128
    by_contra hk16
    push Not at hk16
    set k := C - B
    have hk_ge : 16 ≤ k := hk16
    have hv2 := v2_suranyi_ineq (by omega) hAB hBC hEq
    have hpow : (B + 1) ^ k ≤ A.factorial := succ_pow_le_factorial_of_mul (by omega) hEq
    have h2pow : 2 ^ A * (B + 1) ^ k ≤ (A + 1) ^ A :=
      (Nat.mul_le_mul_left (2 ^ A) hpow).trans (two_pow_mul_factorial_le A)
    have hk_lt_A : k < A := by
      by_contra hkA
      push Not at hkA
      have h1 : (A + 1) ^ A ≤ (A + 1) ^ k := Nat.pow_le_pow_right (by omega) hkA
      have h2 : (A + 1) ^ k ≤ (B + 1) ^ k := Nat.pow_le_pow_left (by omega) k
      have h3 : 2 ^ A * (A + 1) ^ A ≤ 1 * (A + 1) ^ A := by
        rw [one_mul]; exact (Nat.mul_le_mul_left (2 ^ A) (h1.trans h2)).trans h2pow
      have h2A : 2 ^ A ≤ 1 := Nat.le_of_mul_le_mul_right h3 (by positivity)
      have : 2 ≤ 2 ^ A := Nat.le_self_pow (by omega) 2
      omega
    set L := Nat.log 2 B
    have h2B : 2 ^ L ≤ B := Nat.pow_log_le_self 2 (by omega)
    have h1 : 2 ^ (A + k * L) < 2 ^ A * (B + 1) ^ k := by
      rw [pow_add, mul_comm k L, pow_mul]
      exact Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_left (Nat.lt_succ_of_le h2B) (by omega)) (by positivity)
    have hsA : (Nat.digits 2 A).sum ≤ 10 := by
      have hle : ∀ x ∈ Nat.digits 2 A, x ≤ 1 := fun x hx =>
        Nat.lt_succ_iff.mp (Nat.digits_lt_base (by norm_num) hx)
      have hsum : (Nat.digits 2 A).sum ≤ (Nat.digits 2 A).length := by
        simpa using List.sum_le_sum (fun x hx => hle x hx)
      rw [Nat.length_digits 2 A (by norm_num) (by omega)] at hsum
      have hlogA : Nat.log 2 A < 10 := by
        rw [Nat.log_lt_iff_lt_pow (by norm_num) (by omega)]; omega
      omega
    have hA8 : (A + 1) ^ 8 < 2 ^ 76 :=
      (Nat.pow_le_pow_left (by omega : A + 1 ≤ 700) 8).trans_lt (by norm_num)
    have h2_76 : (2 ^ 8) ^ (A + k * L) < (2 ^ 76) ^ A := by
      calc (2 ^ 8) ^ (A + k * L)
          = (2 ^ (A + k * L)) ^ 8 := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ < (2 ^ A * (B + 1) ^ k) ^ 8 := Nat.pow_lt_pow_left h1 (by norm_num)
        _ ≤ ((A + 1) ^ A) ^ 8 := Nat.pow_le_pow_left h2pow 8
        _ = ((A + 1) ^ 8) ^ A := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ < (2 ^ 76) ^ A := Nat.pow_lt_pow_left hA8 (by omega)
    rw [← pow_mul, ← pow_mul] at h2_76
    have hLk76 : 8 * (A + k * L) < 76 * A :=
      (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2_76
    have hL_ge7 : 7 ≤ L := by
      have hlog128 : Nat.log 2 (2 ^ 7) = 7 := Nat.log_pow (by norm_num) 7
      have : Nat.log 2 (2 ^ 7) ≤ L := Nat.log_mono_right (by omega)
      omega
    have hLk_bound : 2 * (k * L) < 17 * A := by omega
    by_cases h512 : 512 ≤ A
    · have hL_ge9 : 9 ≤ L := by
        have hlog512 : Nat.log 2 (2 ^ 9) = 9 := Nat.log_pow (by norm_num) 9
        have : Nat.log 2 (2 ^ 9) ≤ L := Nat.log_mono_right (by omega)
        omega
      have h1z : 2 * ((k : ℤ) * (L : ℤ)) < 17 * (A : ℤ) := by exact_mod_cast hLk_bound
      have h2z : (A : ℤ) ≤ (k : ℤ) + (L : ℤ) + 10 := by exact_mod_cast (by omega : A ≤ k + L + 10)
      have hLz : 9 ≤ (L : ℤ) := by exact_mod_cast hL_ge9
      have hkz : 16 ≤ (k : ℤ) := by exact_mod_cast hk_ge
      have hAz : 512 ≤ (A : ℤ) := by exact_mod_cast h512
      nlinarith only [h1z, h2z, hLz, hkz, hAz]
    · push Not at h512
      -- 128 ≤ A < 512: `(A + 1) ≤ 512 = 2^9`, so `A + k * L < 9 * A`, i.e., `k * L < 8 * A`!
      have h2_9 : 2 ^ (A + k * L) < (2 ^ 9) ^ A := by
        calc 2 ^ (A + k * L) < 2 ^ A * (B + 1) ^ k := h1
          _ ≤ (A + 1) ^ A := h2pow
          _ ≤ (2 ^ 9) ^ A := Nat.pow_le_pow_left (by omega) A
      rw [← pow_mul] at h2_9
      have hLk9 : A + k * L < 9 * A :=
        (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2_9
      by_cases h256 : 256 ≤ A
      · have hL_ge8 : 8 ≤ L := by
          have hlog256 : Nat.log 2 (2 ^ 8) = 8 := Nat.log_pow (by norm_num) 8
          have : Nat.log 2 (2 ^ 8) ≤ L := Nat.log_mono_right (by omega)
          omega
        have hk_hi : 9 * k ≤ 8 * A := by
          have h1' : 2 ^ A * (A + 1) ^ k ≤ (A + 1) ^ A :=
            (Nat.mul_le_mul_left (2 ^ A) (Nat.pow_le_pow_left (by omega) k)).trans h2pow
          have h2' : 2 ^ A ≤ (A + 1) ^ (A - k) := by
            have hmul' : 2 ^ A * (A + 1) ^ k ≤ (A + 1) ^ (A - k) * (A + 1) ^ k := by
              rwa [← pow_add, Nat.sub_add_cancel hk_lt_A.le]
            exact Nat.le_of_mul_le_mul_right hmul' (by positivity)
          have h3' : 2 ^ A ≤ (2 ^ 9) ^ (A - k) := h2'.trans (Nat.pow_le_pow_left (by omega) (A - k))
          rw [← pow_mul] at h3'
          have hle := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h3'
          omega
        have h1z : (k : ℤ) * (L : ℤ) < 8 * (A : ℤ) := by exact_mod_cast (by omega : k * L < 8 * A)
        have h2z : (A : ℤ) ≤ (k : ℤ) + (L : ℤ) + 10 := by exact_mod_cast (by omega : A ≤ k + L + 10)
        have hLz : 8 ≤ (L : ℤ) := by exact_mod_cast hL_ge8
        have hkz : 16 ≤ (k : ℤ) := by exact_mod_cast hk_ge
        have hAz : 256 ≤ (A : ℤ) := by exact_mod_cast h256
        have hkhiz : 9 * (k : ℤ) ≤ 8 * (A : ℤ) := by exact_mod_cast hk_hi
        nlinarith only [h1z, h2z, hLz, hkz, hAz, hkhiz]
      · -- 128 ≤ A < 256: `A + 1 ≤ 256 = 2^8`, so `k * L < 7 * A` and `8 * k ≤ 7 * A`
        push Not at h256
        have h2_8 : 2 ^ (A + k * L) < (2 ^ 8) ^ A := by
          calc 2 ^ (A + k * L) < 2 ^ A * (B + 1) ^ k := h1
            _ ≤ (A + 1) ^ A := h2pow
            _ ≤ (2 ^ 8) ^ A := Nat.pow_le_pow_left (by omega) A
        rw [← pow_mul] at h2_8
        have hLk8 : A + k * L < 8 * A :=
          (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2_8
        have hk_hi : 8 * k ≤ 7 * A := by
          have h1' : 2 ^ A * (A + 1) ^ k ≤ (A + 1) ^ A :=
            (Nat.mul_le_mul_left (2 ^ A) (Nat.pow_le_pow_left (by omega) k)).trans h2pow
          have h2' : 2 ^ A ≤ (A + 1) ^ (A - k) := by
            have hmul' : 2 ^ A * (A + 1) ^ k ≤ (A + 1) ^ (A - k) * (A + 1) ^ k := by
              rwa [← pow_add, Nat.sub_add_cancel hk_lt_A.le]
            exact Nat.le_of_mul_le_mul_right hmul' (by positivity)
          have h3' : 2 ^ A ≤ (2 ^ 8) ^ (A - k) := h2'.trans (Nat.pow_le_pow_left (by omega) (A - k))
          rw [← pow_mul] at h3'
          have hle := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h3'
          omega
        have hsA8 : (Nat.digits 2 A).sum ≤ 8 := by
          have hle : ∀ x ∈ Nat.digits 2 A, x ≤ 1 := fun x hx =>
            Nat.lt_succ_iff.mp (Nat.digits_lt_base (by norm_num) hx)
          have hsum : (Nat.digits 2 A).sum ≤ (Nat.digits 2 A).length := by
            simpa using List.sum_le_sum (fun x hx => hle x hx)
          rw [Nat.length_digits 2 A (by norm_num) (by omega)] at hsum
          have hlogA : Nat.log 2 A < 8 := by
            rw [Nat.log_lt_iff_lt_pow (by norm_num) (by omega)]; omega
          omega
        have h1z : (k : ℤ) * (L : ℤ) < 7 * (A : ℤ) := by exact_mod_cast (by omega : k * L < 7 * A)
        have h2z : (A : ℤ) ≤ (k : ℤ) + (L : ℤ) + 8 := by exact_mod_cast (by omega : A ≤ k + L + 8)
        have hLz : 7 ≤ (L : ℤ) := by exact_mod_cast hL_ge7
        have hkz : 16 ≤ (k : ℤ) := by exact_mod_cast hk_ge
        have hAz : 128 ≤ (A : ℤ) := by exact_mod_cast h128
        have hkhiz : 8 * (k : ℤ) ≤ 7 * (A : ℤ) := by exact_mod_cast hk_hi
        nlinarith only [h1z, h2z, hLz, hkz, hAz, hkhiz]

private lemma suranyi_prod_of_eq {A B C : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) (hBC : B + 2 ≤ C)
    (hEq : A.factorial * B.factorial = C.factorial) :
    A.factorial = ∏ i ∈ Finset.range (C - B), (B + 1 + i) ∧ C - B ≤ A := by
  have h1 : C.factorial = B.factorial * ∏ i ∈ Finset.range (C - B), (B + 1 + i) := by
    nth_rw 1 [← Nat.add_sub_of_le (by omega : B ≤ C)]
    exact factorial_add B (C - B)
  rw [h1, mul_comm A.factorial B.factorial] at hEq
  have hprod := Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos B) hEq
  have hk_le_A : C - B ≤ A := by
    by_contra hkA
    push Not at hkA
    have hpow : (B + 1) ^ (C - B) ≤ A.factorial := by
      rw [hprod]
      calc (B + 1) ^ (C - B) = ∏ _i ∈ Finset.range (C - B), (B + 1) := by
            rw [Finset.prod_const, Finset.card_range]
        _ ≤ ∏ i ∈ Finset.range (C - B), (B + 1 + i) :=
            Finset.prod_le_prod' fun i _ => by omega
    have h2 : (A + 1) ^ (C - B) ≤ (B + 1) ^ (C - B) := Nat.pow_le_pow_left (by omega) _
    have h3 : A.factorial ≤ A ^ A := Nat.factorial_le_pow A
    have h4 : A ^ A < (A + 1) ^ (A + 1) := by
      calc A ^ A < (A + 1) ^ A := Nat.pow_lt_pow_left (by omega) (by omega)
        _ ≤ (A + 1) ^ (A + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h5 : (A + 1) ^ (A + 1) ≤ (A + 1) ^ (C - B) := Nat.pow_le_pow_right (by omega) hkA
    omega
  exact ⟨hprod, hk_le_A⟩

end Suranyi

open Suranyi

private lemma digitBound (A k : ℕ) (hA : A ≠ 0) (h : A < 2 ^ k) :
    (Nat.digits 2 A).sum ≤ k := by
  have hle : ∀ d ∈ Nat.digits 2 A, d ≤ 1 := fun d hd =>
    Nat.lt_succ_iff.mp (Nat.digits_lt_base (by norm_num) hd)
  have hs : (Nat.digits 2 A).sum ≤ (Nat.digits 2 A).length := by
    simpa using List.sum_le_sum (fun d hd => hle d hd)
  rw [Nat.length_digits 2 A (by norm_num) hA] at hs
  have := (Nat.log_lt_iff_lt_pow (by norm_num : 1 < 2) hA).mpr h
  omega

private lemma boundedFactors {A B C : ℕ}
    (hA : 2 ≤ A) (hAB : A ≤ B) (hBC : B + 2 ≤ C) (he : A.factorial * B.factorial = C.factorial)
    (hC : C ≤ 2 ^ 5973) : A ≤ 6000 ∧ C - B ≤ 15 := by
  have hB : B < 2 ^ 5973 := lt_of_lt_of_le (by omega) hC
  have hv := v2_suranyi_ineq (by omega) hAB hBC he
  have hb : Nat.log 2 B < 5973 := (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hB
  have ha : A ≤ 100000 := by
    by_contra! hn
    have h := k_bound_of_v2_gt_100000 hn hAB hBC he
    have hlog := Real.log_le_log (show (0:ℝ) < A by positivity)
      (show (A : ℝ) ≤ (2 : ℝ)^5973 by exact_mod_cast (hAB.trans hB.le))
    rw [Real.log_pow] at hlog
    have hd := (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr hlog
    have hk : C - B ≤ 6000 := by
      have hr : ((C - B : ℕ) : ℝ) ≤ 6000 := by
        push_cast at hd
        linarith only [h,hd]
      exact_mod_cast hr
    have := digitBound A 5973 (by omega) (lt_of_le_of_lt hAB hB)
    omega
  have hk : C - B ≤ 15 := by
    by_cases h : 700 ≤ A
    · exact k_bound_of_v2_le_100000 h ha hAB hBC he
    · exact k_bound_of_v2_lt_700 hA (by omega) hAB hBC he
  have := digitBound A 17 (by omega) (by omega)
  have := digitBound A 13 (by omega) (by omega)
  exact ⟨by omega,hk⟩


set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_oeis_a359945_R3.H2 := by
  intro A B C hA hAB hBC he h
  obtain ⟨hp, hk⟩ := suranyi_prod_of_eq hA hAB hBC he
  refine ⟨hp, ?_⟩
  set k := C - B
  have hk2 : 2 ≤ k := by omega
  rcases h with h | h
  · obtain ⟨ha,hk'⟩ := boundedFactors hA hAB hBC he h
    change k ≤ 15 at hk'
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hb : ∀ e ∈ SuranyiAsymptotic.blocks B k,
      (if e.swap then (0.14899 : ℝ) else 0.31718) * Real.log e.Q
        + (if e.swap then (0.31718 : ℝ) else 0.14899) * Real.log e.L
        - ∑ p ∈ (e.Q * e.L).primeFactors,
            SuranyiAsymptotic.blockDeficit e.Q e.L e.swap p * Real.log (p : ℝ)
        ≤ max (Real.log e.L / 3) 8.8 + 7 := by
    intro e he'
    have hv := SuranyiAsymptotic.blocks_valid B k e he'
    exact h e.Q e.L e.swap hv.1 hv.2.1
  by_cases hk16 : 16 ≤ k
  · have ha : 100000 < A := by
      by_contra! hle
      have h15 : k ≤ 15 := by
        by_cases h700 : 700 ≤ A
        · exact k_bound_of_v2_le_100000 h700 hle hAB hBC he
        · exact k_bound_of_v2_lt_700 hA (by omega) hAB hBC he
      omega
    have hl := k_bound_of_v2_gt_100000 ha hAB hBC he
    exact (SuranyiAsymptotic.suranyi_gt_cutoff (by omega) hAB hk2 hk hp
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hk16, ha, hl⟩))))) hb).elim
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  by_contra hsmall
  apply SuranyiAsymptotic.suranyi_gt_cutoff (by omega) hAB hk2 hk hp _ hb
  interval_cases k <;> first
    | exact Or.inl ⟨rfl, by omega⟩
    | exact Or.inr (Or.inl ⟨rfl, by omega⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨by decide, by decide, by decide, by omega⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, by decide, by decide, by omega⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, by decide, by decide, by omega⟩))))
