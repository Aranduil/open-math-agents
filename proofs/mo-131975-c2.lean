import OMAStatements.S_mo_131975_c2

/-!
# Disproof of the smooth Brutman-Passow / MO 131975 conjecture

Follows the elementary smooth construction of Valery V. Volchkov and Vitaly V. Volchkov,
On supports of smooth functions with vanishing mth differences of step 1/m (arXiv:2612.16511,
December 2026), adapted to refute `OMA.S_mo_131975_c2.main` at `N = 0`.

We construct a function `f : ℝ → ℝ` of class `C^∞` supported in `(0, 1/2)` such that
`f 0 = 0`, `f (√2 / 10) = 1`, and every alternating binomial sum `L_m(f)` vanishes for all
`m ≥ 1`, hence every uniform-grid divided difference `[0, 1/m, ..., 1; f]` vanishes for all
`m ≥ 1`. In particular `f` cannot agree with any constant polynomial (degree `≤ 0`) on `[0, 1]`.
Because `f` is `C^∞` on `ℝ`, it is also `ContDiffOn ℝ (⊤ : ℕ∞) f (Set.Icc 0 1)` and continuous
on `[0, 1]`.
-/

namespace OMA.P_mo_131975_c2

open Finset

/-! ## Section 1: Uniform-grid divided differences and `L_m` -/

noncomputable def lam (m k : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ m * (m.choose k : ℝ)

noncomputable def L (m : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * lam m j * f ((j : ℝ) / m)

lemma lam_nonneg (m k : ℕ) : 0 ≤ lam m k := by
  unfold lam
  positivity

lemma dividedDifference_uniform (f : ℝ → ℝ) (m : ℕ) (hm : 0 < m) :
    ∀ n i : ℕ,
      OMA.S_mo_131975_c2.dividedDifference
        (fun k => f ((k : ℝ) / m)) (fun k => (k : ℝ) / m) n i =
      (m : ℝ) ^ n / (n.factorial : ℝ) *
        ∑ j ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) * f (((i + j : ℕ) : ℝ) / m)
  | 0, i => by
    simp [OMA.S_mo_131975_c2.dividedDifference]
  | n + 1, i => by
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hstep :
        ((i + n + 1 : ℕ) : ℝ) / m - (i : ℝ) / m = ((n + 1 : ℕ) : ℝ) / m := by
      push_cast
      ring
    simp only [OMA.S_mo_131975_c2.dividedDifference,
      dividedDifference_uniform f m hm n (i + 1),
      dividedDifference_uniform f m hm n i, hstep]
    have hsum :
        ∑ j ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) * f (((i + 1 + j : ℕ) : ℝ) / m) -
          ∑ j ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) * f (((i + j : ℕ) : ℝ) / m) =
        ∑ j ∈ Finset.range (n + 2),
          (-1 : ℝ) ^ (n + 1 - j) * ((n + 1).choose j : ℝ) * f (((i + j : ℕ) : ℝ) / m) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ' _ n,
          Finset.sum_range_succ' (fun j =>
            (-1 : ℝ) ^ (n + 1 - j) * ((n + 1).choose j : ℝ) * f (((i + j : ℕ) : ℝ) / m)) (n + 1),
          Finset.sum_range_succ _ n]
      have hmid :
          ∑ j ∈ Finset.range n,
              (-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) * f (((i + 1 + j : ℕ) : ℝ) / m) -
            ∑ j ∈ Finset.range n,
              (-1 : ℝ) ^ (n - (j + 1)) * (n.choose (j + 1) : ℝ) *
                f (((i + (j + 1) : ℕ) : ℝ) / m) =
          ∑ j ∈ Finset.range n,
            (-1 : ℝ) ^ (n + 1 - (j + 1)) * ((n + 1).choose (j + 1) : ℝ) *
              f (((i + (j + 1) : ℕ) : ℝ) / m) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjn : j < n := Finset.mem_range.mp hj
        have hidx : i + 1 + j = i + (j + 1) := by omega
        have hsub1 : n + 1 - (j + 1) = n - j := by omega
        have hsub2 : n - j = (n - (j + 1)) + 1 := by omega
        rw [hidx, hsub1, hsub2, pow_succ, Nat.choose_succ_succ]
        push_cast
        ring
      have hlast : i + 1 + n = i + (n + 1) := by omega
      rw [hlast]
      simp only [Nat.sub_self, pow_zero, one_mul, Nat.choose_self, Nat.cast_one,
        Nat.choose_zero_right, Nat.sub_zero]
      have hpow : (-1 : ℝ) ^ (n + 1) = -(-1 : ℝ) ^ n := by rw [pow_succ]; ring
      rw [hpow]
      linarith [hmid]
    rw [← mul_sub, hsum, Nat.factorial_succ, pow_succ]
    push_cast
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    have hfact_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hm_ne, hn1_ne, hfact_ne]

lemma dividedDifference_eq_zero_of_L_eq_zero (f : ℝ → ℝ) (m : ℕ) (hm : 0 < m)
    (hL : L m f = 0) :
    OMA.S_mo_131975_c2.dividedDifference
      (fun k => f ((k : ℝ) / m)) (fun k => (k : ℝ) / m) m 0 = 0 := by
  rw [dividedDifference_uniform f m hm m 0]
  have hconv :
      ∑ j ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ (m - j) * (m.choose j : ℝ) * f (((0 + j : ℕ) : ℝ) / m) =
      (-1 : ℝ) ^ m * (2 : ℝ) ^ m * L m f := by
    unfold L lam
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsign : (-1 : ℝ) ^ (m - j) = (-1 : ℝ) ^ m * (-1 : ℝ) ^ j := by
      have : (-1 : ℝ) ^ m = (-1 : ℝ) ^ (m - j) * (-1 : ℝ) ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hjm]
      have hsq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
        rw [← mul_pow]; norm_num
      calc (-1 : ℝ) ^ (m - j)
          = (-1 : ℝ) ^ (m - j) * ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) := by rw [hsq, mul_one]
        _ = ((-1 : ℝ) ^ (m - j) * (-1 : ℝ) ^ j) * (-1 : ℝ) ^ j := by ring
        _ = (-1 : ℝ) ^ m * (-1 : ℝ) ^ j := by rw [← this]
    have h2 : (2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ m = 1 := by
      rw [← mul_pow]; norm_num
    rw [zero_add, hsign]
    calc (-1 : ℝ) ^ m * (-1 : ℝ) ^ j * (m.choose j : ℝ) * f ((j : ℝ) / m)
        = (-1 : ℝ) ^ m * (-1 : ℝ) ^ j * ((2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ m) *
            (m.choose j : ℝ) * f ((j : ℝ) / m) := by rw [h2, mul_one]
      _ = (-1 : ℝ) ^ m * (2 : ℝ) ^ m *
            ((-1 : ℝ) ^ j * ((2 : ℝ)⁻¹ ^ m * (m.choose j : ℝ)) * f ((j : ℝ) / m)) := by ring
  rw [hconv, hL, mul_zero, mul_zero]

/-! ## Section 2: Entropy function `h` and Lemma 2.A -/

noncomputable def h (t : ℝ) : ℝ :=
  t * Real.log (2 * t) + (1 - t) * Real.log (2 * (1 - t))

lemma h_zero : h 0 = Real.log 2 := by
  simp [h]

lemma h_one : h 1 = Real.log 2 := by
  simp [h]

lemma lemma_2A (m k : ℕ) (hm : 0 < m) (hk : k ≤ m) :
    ((m + 1 : ℕ) : ℝ)⁻¹ * Real.exp (-(m : ℝ) * h ((k : ℝ) / m)) ≤ lam m k ∧
      lam m k ≤ Real.exp (-(m : ℝ) * h ((k : ℝ) / m)) := by
  have h2pow : Real.exp (-(m : ℝ) * Real.log 2) = (2 : ℝ)⁻¹ ^ m := by
    rw [neg_mul, Real.exp_neg, show (m : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ m) by
      rw [Real.log_pow], Real.exp_log (by positivity), inv_pow]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.cast_zero, zero_div, h_zero, h2pow, lam, Nat.choose_zero_right, Nat.cast_one,
      mul_one]
    constructor
    · have : ((m + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := by
        exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos m)
      nlinarith [pow_nonneg (inv_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2)) m]
    · exact le_rfl
  by_cases hkm : k = m
  · subst hkm
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    simp only [div_self hk_ne, h_one, h2pow, lam, Nat.choose_self, Nat.cast_one, mul_one]
    constructor
    · have : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := by
        exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos k)
      nlinarith [pow_nonneg (inv_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2)) k]
    · exact le_rfl
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
  have hk_lt : k < m := lt_of_le_of_ne hk hkm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let p : ℝ := (k : ℝ) / m
  have hp_pos : 0 < p := by positivity
  have h1p_eq : 1 - p = ((m - k : ℕ) : ℝ) / m := by
    simp only [p]
    rw [Nat.cast_sub hk]
    field_simp [hm_pos.ne']
  have h1p_pos : 0 < 1 - p := by
    rw [h1p_eq]
    have : 0 < m - k := by omega
    positivity
  let a : ℕ → ℝ := fun j => (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j)
  have ha_nonneg : ∀ j, 0 ≤ a j := fun j => by
    dsimp [a]
    positivity
  have hsum_a : ∑ j ∈ Finset.range (m + 1), a j = 1 := by
    have hbin := add_pow p (1 - p) m
    rw [add_sub_cancel, one_pow] at hbin
    rw [hbin]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [a]
    ring
  have hratio : ∀ j < m,
      a (j + 1) * (((j + 1 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ)) =
      a j * (((m - j : ℕ) : ℝ) * (k : ℝ)) := by
    intro j hj
    have hch : (m.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
        (m.choose j : ℝ) * ((m - j : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq m j
    have hsub : m - j = (m - (j + 1)) + 1 := by omega
    have hsub_r : ((m - j : ℕ) : ℝ) = ((m - (j + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast hsub
    have hp1 : p = (k : ℝ) / m := rfl
    dsimp [a]
    rw [hsub, pow_succ (1 - p), pow_succ p, h1p_eq, ← hsub_r]
    calc (m.choose (j + 1) : ℝ) * (p ^ j * p) * ((((m - k : ℕ) : ℝ) / m) ^ (m - (j + 1))) *
            (((j + 1 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ))
        = ((m.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) * p ^ j *
            ((((m - k : ℕ) : ℝ) / m) ^ (m - (j + 1))) * (p * ((m - k : ℕ) : ℝ)) := by ring
      _ = ((m.choose j : ℝ) * ((m - j : ℕ) : ℝ)) * p ^ j *
            ((((m - k : ℕ) : ℝ) / m) ^ (m - (j + 1))) * ((((m - k : ℕ) : ℝ) / m) * (k : ℝ)) := by
          rw [hch, hp1]
          ring
      _ = (m.choose j : ℝ) * p ^ j *
            ((((m - k : ℕ) : ℝ) / m) ^ (m - (j + 1)) * (((m - k : ℕ) : ℝ) / m)) *
            (((m - j : ℕ) : ℝ) * (k : ℝ)) := by ring
  have ha_le_succ : ∀ j < k, a j ≤ a (j + 1) := by
    intro j hj
    have hjm : j < m := lt_trans hj hk_lt
    have hr := hratio j hjm
    have hpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ) := by
      have : 0 < m - k := by omega
      positivity
    have hineq : ((j + 1 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ) ≤ ((m - j : ℕ) : ℝ) * (k : ℝ) := by
      have hnat : (j + 1) * (m - k) ≤ (m - j) * k := by
        zify [hk, hjm.le]
        nlinarith
      exact_mod_cast hnat
    nlinarith [ha_nonneg j]
  have ha_succ_le : ∀ j, k ≤ j → j < m → a (j + 1) ≤ a j := by
    intro j hkj hjm
    have hr := hratio j hjm
    have hpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ) := by
      have : 0 < m - k := by omega
      positivity
    have hineq : ((m - j : ℕ) : ℝ) * (k : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * ((m - k : ℕ) : ℝ) := by
      have hnat : (m - j) * k ≤ (j + 1) * (m - k) := by
        zify [hk, hjm.le]
        nlinarith
      exact_mod_cast hnat
    nlinarith [ha_nonneg j]
  have ha_le_ak : ∀ j ≤ m, a j ≤ a k := by
    intro j hj
    rcases le_or_gt j k with hjk | hkj
    · have hmono : ∀ u v : ℕ, u ≤ v → v ≤ k → a u ≤ a v := by
        intro u v huv hvk
        induction v with
        | zero =>
          have : u = 0 := by omega
          subst this; exact le_rfl
        | succ v ihv =>
          rcases eq_or_lt_of_le huv with rfl | hlt
          · exact le_rfl
          · exact le_trans (ihv (by omega) (by omega)) (ha_le_succ v (by omega))
      exact hmono j k hjk le_rfl
    · have hmono : ∀ d : ℕ, k + d ≤ m → a (k + d) ≤ a k := by
        intro d hd
        induction d with
        | zero => simp
        | succ d ihd =>
          exact le_trans (ha_succ_le (k + d) (by omega) (by omega)) (ihd (by omega))
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj.le
      exact hmono d hj
  have hak_le_one : a k ≤ 1 := by
    rw [← hsum_a]
    exact Finset.single_le_sum (fun j _ => ha_nonneg j) (Finset.mem_range.mpr (by omega))
  have hone_le : 1 ≤ ((m + 1 : ℕ) : ℝ) * a k := by
    rw [← hsum_a]
    calc ∑ j ∈ Finset.range (m + 1), a j
        ≤ ∑ _j ∈ Finset.range (m + 1), a k :=
          Finset.sum_le_sum fun j hj => ha_le_ak j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      _ = ((m + 1 : ℕ) : ℝ) * a k := by simp
  have hak_eq : a k = lam m k * Real.exp ((m : ℝ) * h p) := by
    have hexp : Real.exp ((m : ℝ) * h p) =
        (2 * p) ^ k * (2 * (1 - p)) ^ (m - k) := by
      have harg : (m : ℝ) * h p =
          (k : ℝ) * Real.log (2 * p) + ((m - k : ℕ) : ℝ) * Real.log (2 * (1 - p)) := by
        simp only [h, p]
        rw [Nat.cast_sub hk]
        field_simp [hm_pos.ne']
      rw [harg, Real.exp_add,
        show (k : ℝ) * Real.log (2 * p) = Real.log ((2 * p) ^ k) by rw [Real.log_pow],
        show ((m - k : ℕ) : ℝ) * Real.log (2 * (1 - p)) =
          Real.log ((2 * (1 - p)) ^ (m - k)) by rw [Real.log_pow],
        Real.exp_log (by positivity), Real.exp_log (by positivity)]
    rw [hexp, mul_pow, mul_pow]
    have h2 : (2 : ℝ)⁻¹ ^ m * ((2 : ℝ) ^ k * (2 : ℝ) ^ (m - k)) = 1 := by
      rw [← pow_add, Nat.add_sub_cancel' hk, ← mul_pow]; norm_num
    dsimp [a, lam]
    calc (m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k)
        = ((2 : ℝ)⁻¹ ^ m * ((2 : ℝ) ^ k * (2 : ℝ) ^ (m - k))) *
            (m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k) := by rw [h2, one_mul]
      _ = (2 : ℝ)⁻¹ ^ m * (m.choose k : ℝ) *
            ((2 : ℝ) ^ k * p ^ k * ((2 : ℝ) ^ (m - k) * (1 - p) ^ (m - k))) := by ring
  have hexp_pos : 0 < Real.exp ((m : ℝ) * h p) := Real.exp_pos _
  have hneg : Real.exp (-(m : ℝ) * h p) = (Real.exp ((m : ℝ) * h p))⁻¹ := by
    rw [neg_mul, Real.exp_neg]
  rw [show (k : ℝ) / m = p from rfl, hneg]
  constructor
  · rw [hak_eq] at hone_le
    have h1 : ((m + 1 : ℕ) : ℝ)⁻¹ ≤ lam m k * Real.exp ((m : ℝ) * h p) := by
      have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      rw [inv_le_iff_one_le_mul₀ hm1_pos]
      linarith
    calc ((m + 1 : ℕ) : ℝ)⁻¹ * (Real.exp ((m : ℝ) * h p))⁻¹
        ≤ (lam m k * Real.exp ((m : ℝ) * h p)) * (Real.exp ((m : ℝ) * h p))⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hexp_pos.le)
      _ = lam m k := by field_simp [hexp_pos.ne']
  · rw [hak_eq] at hak_le_one
    calc lam m k
        = (lam m k * Real.exp ((m : ℝ) * h p)) * (Real.exp ((m : ℝ) * h p))⁻¹ := by
          field_simp [hexp_pos.ne']
      _ ≤ 1 * (Real.exp ((m : ℝ) * h p))⁻¹ :=
          mul_le_mul_of_nonneg_right hak_le_one (inv_nonneg.mpr hexp_pos.le)
      _ = (Real.exp ((m : ℝ) * h p))⁻¹ := one_mul _

/-! ## Section 3: Derivative and MVT bounds for `h` near `x₀ = 1/4` -/

noncomputable def alpha : ℝ := Real.log 3

lemma alpha_gt_one : 1 < alpha := by
  unfold alpha
  have hlt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hlt

lemma alpha_pos : 0 < alpha :=
  lt_trans zero_lt_one alpha_gt_one

lemma hasDerivAt_h {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt h (Real.log (u / (1 - u))) u := by
  have h1u : 0 < 1 - u := by linarith
  have h2u : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by
    have := (hasDerivAt_id u).const_mul (2 : ℝ)
    exact (this.congr_deriv (mul_one 2)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hA : HasDerivAt (fun x : ℝ => x * Real.log (2 * x))
      (1 * Real.log (2 * u) + u * ((2 * u)⁻¹ * 2)) u := by
    have hlog2u : HasDerivAt (fun x : ℝ => Real.log (2 * x)) ((2 * u)⁻¹ * 2) u :=
      h2u.log (by linarith) |> fun h => h.congr_deriv (by ring)
    exact (hasDerivAt_id u).mul hlog2u
  have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
    have := (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
    exact (this.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have h21u : HasDerivAt (fun x : ℝ => 2 * (1 - x)) (-2) u := by
    have := hsub.const_mul (2 : ℝ)
    exact (this.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hB : HasDerivAt (fun x : ℝ => (1 - x) * Real.log (2 * (1 - x)))
      ((-1) * Real.log (2 * (1 - u)) + (1 - u) * ((2 * (1 - u))⁻¹ * (-2))) u := by
    have hlog21u : HasDerivAt (fun x : ℝ => Real.log (2 * (1 - x))) ((2 * (1 - u))⁻¹ * (-2)) u :=
      h21u.log (by linarith) |> fun h => h.congr_deriv (by ring)
    exact hsub.mul hlog21u
  refine (hA.add hB).congr_deriv ?_
  rw [Real.log_div hu0.ne' h1u.ne', Real.log_mul (by norm_num) hu0.ne',
    Real.log_mul (by norm_num) h1u.ne']
  field_simp [hu0.ne', h1u.ne']
  ring

lemma hasDerivAt_h0 {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 5) :
    HasDerivAt (fun x : ℝ => h (1 / 4 - x)) (Real.log ((1 - (1 / 4 - s)) / (1 / 4 - s))) s := by
  have hu0 : 0 < 1 / 4 - s := by linarith
  have hu1 : 1 / 4 - s < 1 := by linarith
  have hsub : HasDerivAt (fun x : ℝ => 1 / 4 - x) (-1) s :=
    ((hasDerivAt_const s (1 / 4 : ℝ)).sub (hasDerivAt_id s)).congr_deriv (by ring)
  refine ((hasDerivAt_h hu0 hu1).comp s hsub).congr_deriv ?_
  rw [mul_neg_one, ← Real.log_inv, inv_div]

lemma h_sub_ge {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 5) :
    alpha * t ≤ h (1 / 4 - t) - h (1 / 4) := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp
  have hcont : ContinuousOn (fun x : ℝ => h (1 / 4 - x)) (Set.Icc 0 t) :=
    fun x hx => (hasDerivAt_h0 hx.1 (le_trans hx.2 ht1)).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo 0 t,
      HasDerivAt (fun y : ℝ => h (1 / 4 - y))
        (Real.log ((1 - (1 / 4 - x)) / (1 / 4 - x))) x :=
    fun x hx => hasDerivAt_h0 hx.1.le (le_trans hx.2.le ht1)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ => h (1 / 4 - y))
    (fun x : ℝ => Real.log ((1 - (1 / 4 - x)) / (1 / 4 - x))) ht_pos hcont hdiff
  have hlog : alpha ≤ Real.log ((1 - (1 / 4 - ξ)) / (1 / 4 - ξ)) := by
    unfold alpha
    refine Real.log_le_log (by norm_num) ?_
    have hpos : 0 < 1 / 4 - ξ := by linarith [hξ.2]
    rw [le_div_iff₀ hpos]
    linarith [hξ.1]
  rw [sub_zero, sub_zero] at hslope
  have heq : h (1 / 4 - t) - h (1 / 4) =
      Real.log ((1 - (1 / 4 - ξ)) / (1 / 4 - ξ)) * t := by
    have := (eq_div_iff ht_pos.ne').mp hslope
    linarith
  rw [heq]
  nlinarith

lemma h_sub_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 1000) :
    h (1 / 4 - t) - h (1 / 4) ≤ (103 / 100) * alpha * t := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp
  have ht5 : t ≤ 1 / 5 := by linarith
  have hcont : ContinuousOn (fun x : ℝ => h (1 / 4 - x)) (Set.Icc 0 t) :=
    fun x hx => (hasDerivAt_h0 hx.1 (le_trans hx.2 ht5)).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo 0 t,
      HasDerivAt (fun y : ℝ => h (1 / 4 - y))
        (Real.log ((1 - (1 / 4 - x)) / (1 / 4 - x))) x :=
    fun x hx => hasDerivAt_h0 hx.1.le (le_trans hx.2.le ht5)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ => h (1 / 4 - y))
    (fun x : ℝ => Real.log ((1 - (1 / 4 - x)) / (1 / 4 - x))) ht_pos hcont hdiff
  have hlog : Real.log ((1 - (1 / 4 - ξ)) / (1 / 4 - ξ)) ≤ (103 / 100) * alpha := by
    have hu_pos : 0 < 1 / 4 - ξ := by linarith [hξ.2]
    have hnum_pos : 0 < 1 - (1 / 4 - ξ) := by linarith [hξ.1]
    have hq_pos : 0 < (1 - (1 / 4 - ξ)) / (3 * (1 / 4 - ξ)) := by positivity
    have hsub := Real.log_le_sub_one_of_pos hq_pos
    rw [Real.log_div hnum_pos.ne' (by linarith),
        Real.log_mul (by norm_num) hu_pos.ne'] at hsub
    have hbd : (1 - (1 / 4 - ξ)) / (3 * (1 / 4 - ξ)) - 1 ≤ 7 / 1000 := by
      rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
      linarith [hξ.2]
    have hlog_sub : Real.log ((1 - (1 / 4 - ξ)) / (1 / 4 - ξ)) - alpha ≤ 7 / 1000 := by
      unfold alpha
      rw [Real.log_div hnum_pos.ne' hu_pos.ne']
      linarith
    linarith [alpha_gt_one]
  rw [sub_zero, sub_zero] at hslope
  have heq : h (1 / 4 - t) - h (1 / 4) =
      Real.log ((1 - (1 / 4 - ξ)) / (1 / 4 - ξ)) * t := by
    have := (eq_div_iff ht_pos.ne').mp hslope
    linarith
  rw [heq]
  nlinarith

/-! ## Section 4: Fourth root `qrt` and elementary coprime integers in short intervals (Lemma 2.B) -/

noncomputable def qrt (n : ℕ) : ℝ :=
  Real.sqrt (Real.sqrt (n : ℝ))

lemma qrt_nonneg (n : ℕ) : 0 ≤ qrt n :=
  Real.sqrt_nonneg _

lemma qrt_pow_four (n : ℕ) : qrt n ^ 4 = (n : ℝ) := by
  unfold qrt
  have h1 : Real.sqrt (Real.sqrt (n : ℝ)) ^ 2 = Real.sqrt (n : ℝ) :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  have h2 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg n)
  calc Real.sqrt (Real.sqrt (n : ℝ)) ^ 4
      = (Real.sqrt (Real.sqrt (n : ℝ)) ^ 2) ^ 2 := by ring
    _ = Real.sqrt (n : ℝ) ^ 2 := by rw [h1]
    _ = (n : ℝ) := h2

lemma qrt_mono {m n : ℕ} (h : m ≤ n) : qrt m ≤ qrt n := by
  unfold qrt
  exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (Nat.cast_le.mpr h))

lemma qrt_ge_of_pow_four_le {c : ℝ} {n : ℕ} (h : c ^ 4 ≤ (n : ℝ)) :
    c ≤ qrt n := by
  rw [← qrt_pow_four n] at h
  exact le_of_pow_le_pow_left₀ (by norm_num) (qrt_nonneg n) h

lemma prod_primes_dvd_iff {J : Finset ℕ} (hJ : ∀ p ∈ J, Nat.Prime p) (k : ℕ) :
    (∏ p ∈ J, p) ∣ k ↔ ∀ p ∈ J, p ∣ k := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hp : Nat.Prime p := hJ p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, Nat.Prime q := fun q hq => hJ q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hps]
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hqp : p ≠ q := fun heq => hps (heq ▸ hq)
      exact (Nat.coprime_primes hp (hs q hq)).mpr hqp
    constructor
    · intro hdvd q hq
      rcases Finset.mem_insert.mp hq with rfl | hqs
      · exact dvd_trans (dvd_mul_right q _) hdvd
      · exact (ih hs).mp (dvd_trans (dvd_mul_left _ p) hdvd) q hqs
    · intro hall
      exact hcop.mul_dvd_of_dvd_of_dvd
        (hall p (Finset.mem_insert_self p s))
        ((ih hs).mpr fun q hq => hall q (Finset.mem_insert_of_mem hq))

lemma coprime_indicator_eq_sum (n k : ℕ) (hn : 0 < n) :
    (if Nat.Coprime k n then (1 : ℝ) else 0) =
      ∑ J ∈ n.primeFactors.powerset,
        (-1 : ℝ) ^ J.card * (if (∏ p ∈ J, p) ∣ k then (1 : ℝ) else 0) := by
  classical
  let T := n.primeFactors.filter (fun p => p ∣ k)
  have hsum :
      ∑ J ∈ n.primeFactors.powerset,
          (-1 : ℝ) ^ J.card * (if (∏ p ∈ J, p) ∣ k then (1 : ℝ) else 0) =
      ∑ J ∈ T.powerset, (-1 : ℝ) ^ J.card := by
    have hfilt :
        n.primeFactors.powerset.filter (fun J => (∏ p ∈ J, p) ∣ k) = T.powerset := by
      ext J
      simp only [Finset.mem_filter, Finset.mem_powerset, T, Finset.subset_iff]
      constructor
      · rintro ⟨hJsub, hdvd⟩ p hp
        refine ⟨hJsub hp, ?_⟩
        exact (prod_primes_dvd_iff (fun q hq => Nat.prime_of_mem_primeFactors (hJsub hq)) k).mp
          hdvd p hp
      · intro hsub
        refine ⟨fun p hp => (hsub hp).1, ?_⟩
        exact (prod_primes_dvd_iff (fun q hq => Nat.prime_of_mem_primeFactors (hsub hq).1) k).mpr
          fun p hp => (hsub hp).2
    have heq :
        ∑ J ∈ n.primeFactors.powerset,
            (-1 : ℝ) ^ J.card * (if (∏ p ∈ J, p) ∣ k then (1 : ℝ) else 0) =
        ∑ J ∈ n.primeFactors.powerset,
            if (∏ p ∈ J, p) ∣ k then (-1 : ℝ) ^ J.card else 0 := by
      refine Finset.sum_congr rfl fun J _ => ?_
      split_ifs <;> ring
    rw [heq, ← Finset.sum_filter, hfilt]
  rw [hsum]
  have hprod : ∑ J ∈ T.powerset, (-1 : ℝ) ^ J.card = ∏ _p ∈ T, (1 + (-1 : ℝ)) := by
    have := Finset.prod_add (fun _ : ℕ => (-1 : ℝ)) (fun _ : ℕ => (1 : ℝ)) T
    simpa only [Finset.prod_const, one_pow, one_mul, mul_one, add_comm] using this.symm
  rw [hprod]
  have hT_empty : T = ∅ ↔ Nat.Coprime k n := by
    constructor
    · intro hT
      by_contra hnc
      have hgt : 1 < Nat.gcd k n := by
        have hpos : 0 < Nat.gcd k n := Nat.gcd_pos_of_pos_right k hn
        exact lt_of_le_of_ne hpos (fun heq => hnc (by simpa [Nat.Coprime] using heq.symm))
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hgt.ne'
      have hpmem : p ∈ T := by
        refine Finset.mem_filter.mpr ⟨?_, dvd_trans hpd (Nat.gcd_dvd_left k n)⟩
        exact Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpd (Nat.gcd_dvd_right k n), hn.ne'⟩
      rw [hT] at hpmem
      exact Finset.notMem_empty p hpmem
    · intro hcop
      refine Finset.eq_empty_of_forall_notMem fun p hp => ?_
      obtain ⟨hpn, hpk⟩ := Finset.mem_filter.mp hp
      have hpr := Nat.prime_of_mem_primeFactors hpn
      have hpn' := Nat.dvd_of_mem_primeFactors hpn
      have hd : p ∣ Nat.gcd k n := Nat.dvd_gcd hpk hpn'
      rw [hcop.gcd_eq_one] at hd
      exact hpr.not_dvd_one hd
  by_cases hcop : Nat.Coprime k n
  · simp [hcop, hT_empty.mpr hcop]
  · have hne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr (mt hT_empty.mp hcop)
    simp only [hcop, if_false, add_neg_cancel]
    exact (Finset.prod_eq_zero hne.choose_spec rfl).symm

lemma card_multiples_Ioc (A B d : ℕ) (hd : 0 < d) :
    ((Finset.Ioc A B).filter (fun k => d ∣ k)).card = B / d - A / d := by
  have hbij : ((Finset.Ioc A B).filter (fun k => d ∣ k)).card =
      (Finset.Ioc (A / d) (B / d)).card := by
    refine Finset.card_bij (fun k _ => k / d) ?_ ?_ ?_
    · intro k hk
      obtain ⟨hkI, hdvd⟩ := Finset.mem_filter.mp hk
      obtain ⟨hAk, hkB⟩ := Finset.mem_Ioc.mp hkI
      refine Finset.mem_Ioc.mpr ⟨?_, Nat.div_le_div_right hkB⟩
      obtain ⟨q, rfl⟩ := hdvd
      rw [Nat.mul_div_cancel_left q hd]
      exact (Nat.div_lt_iff_lt_mul hd).mpr (by linarith)
    · intro k1 hk1 k2 hk2 heq
      obtain ⟨q1, rfl⟩ := (Finset.mem_filter.mp hk1).2
      obtain ⟨q2, rfl⟩ := (Finset.mem_filter.mp hk2).2
      rw [Nat.mul_div_cancel_left q1 hd, Nat.mul_div_cancel_left q2 hd] at heq
      rw [heq]
    · intro q hq
      obtain ⟨hAq, hqB⟩ := Finset.mem_Ioc.mp hq
      refine ⟨d * q, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, dvd_mul_right d q⟩,
        Nat.mul_div_cancel_left q hd⟩
      · have := (Nat.div_lt_iff_lt_mul hd).mp hAq
        linarith
      · have := (Nat.le_div_iff_mul_le hd).mp hqB
        linarith
  rw [hbij, Nat.card_Ioc]

lemma two_pow_primeFactors_le (n : ℕ) (hn : 0 < n) :
    (2 : ℝ) ^ n.primeFactors.card ≤ 64 * qrt n := by
  classical
  have hnat : 16 ^ n.primeFactors.card ≤ 16 ^ 6 * n := by
    let small := n.primeFactors.filter (fun p => p < 16)
    let large := n.primeFactors.filter (fun p => 16 ≤ p)
    have hsplit : n.primeFactors.card = small.card + large.card := by
      have := Finset.card_filter_add_card_filter_not (s := n.primeFactors) (p := fun p => p < 16)
      simp only [not_lt] at this
      exact this.symm
    have hsmall_sub : small ⊆ ({2, 3, 5, 7, 11, 13} : Finset ℕ) := by
      intro p hp
      obtain ⟨hpm, hlt⟩ := Finset.mem_filter.mp hp
      have hpr := Nat.prime_of_mem_primeFactors hpm
      interval_cases p <;> first | exact absurd hpr (by decide) | simp
    have hsmall_le : small.card ≤ 6 :=
      le_trans (Finset.card_le_card hsmall_sub) (by decide)
    have hlarge_le : 16 ^ large.card ≤ n := by
      calc 16 ^ large.card
          = ∏ _p ∈ large, 16 := by simp
        _ ≤ ∏ p ∈ large, p :=
            Finset.prod_le_prod' fun p hp => (Finset.mem_filter.mp hp).2
        _ ≤ ∏ p ∈ n.primeFactors, p := by
            refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
            intro p hp _
            exact (Nat.prime_of_mem_primeFactors hp).one_lt.le
        _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
    rw [hsplit, pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hsmall_le) hlarge_le
  have hreal : ((2 : ℝ) ^ n.primeFactors.card) ^ 4 ≤ (64 * qrt n) ^ 4 := by
    rw [mul_pow, qrt_pow_four]
    have h1 : ((2 : ℝ) ^ n.primeFactors.card) ^ 4 = (16 : ℝ) ^ n.primeFactors.card := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h1]
    have : (64 : ℝ) ^ 4 = (16 : ℝ) ^ 6 := by norm_num
    rw [this]
    exact_mod_cast hnat
  exact le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg (by norm_num) (qrt_nonneg n)) hreal

lemma exists_coprime_in_interval (n : ℕ) (hn : 2 ^ 48 * 10 ^ 8 + 1 ≤ n) :
    ∃ k : ℕ, Nat.Coprime k n ∧
      (1 / 4 : ℝ) * n - (101 / 100) * qrt n ^ 3 < k ∧
      (k : ℝ) ≤ (1 / 4 : ℝ) * n - qrt n ^ 3 := by
  classical
  have hn_pos : 0 < n := by omega
  have hqrt_gt : (409600 : ℝ) < qrt n := by
    have h1 : (409600 : ℝ) ^ 4 < (n : ℝ) := by
      have : (409600 : ℕ) ^ 4 = 2 ^ 48 * 10 ^ 8 := by norm_num
      have : 409600 ^ 4 < n := by omega
      exact_mod_cast this
    rw [← qrt_pow_four n] at h1
    by_contra hle
    push Not at hle
    have := pow_le_pow_left₀ (qrt_nonneg n) hle 4
    linarith
  have hqrt_pos : 0 < qrt n := by linarith
  let a : ℝ := (1 / 4 : ℝ) * n - (101 / 100) * qrt n ^ 3
  let b : ℝ := (1 / 4 : ℝ) * n - qrt n ^ 3
  have ha_pos : 0 < a := by
    dsimp [a]
    rw [← qrt_pow_four n]
    nlinarith [pow_pos hqrt_pos 3]
  have hab : a ≤ b := by
    dsimp [a, b]
    linarith [pow_pos hqrt_pos 3]
  have hba : b - a = (1 / 100 : ℝ) * qrt n ^ 3 := by dsimp [a, b]; ring
  let S := Finset.Ioc ⌊a⌋₊ ⌊b⌋₊
  have hcnt_eq :
      ((S.filter (fun k => Nat.Coprime k n)).card : ℝ) =
        ∑ J ∈ n.primeFactors.powerset,
          (-1 : ℝ) ^ J.card *
            ((S.filter (fun k => (∏ p ∈ J, p) ∣ k)).card : ℝ) := by
    calc ((S.filter (fun k => Nat.Coprime k n)).card : ℝ)
        = ∑ k ∈ S, if Nat.Coprime k n then (1 : ℝ) else 0 := by
          simp
      _ = ∑ k ∈ S, ∑ J ∈ n.primeFactors.powerset,
            (-1 : ℝ) ^ J.card * (if (∏ p ∈ J, p) ∣ k then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun k _ => coprime_indicator_eq_sum n k hn_pos
      _ = ∑ J ∈ n.primeFactors.powerset,
            ∑ k ∈ S, (-1 : ℝ) ^ J.card * (if (∏ p ∈ J, p) ∣ k then (1 : ℝ) else 0) :=
          Finset.sum_comm
      _ = ∑ J ∈ n.primeFactors.powerset,
            (-1 : ℝ) ^ J.card *
              ((S.filter (fun k => (∏ p ∈ J, p) ∣ k)).card : ℝ) := by
          refine Finset.sum_congr rfl fun J _ => ?_
          rw [← Finset.mul_sum]
          simp
  have hmult_lb : ∀ J ∈ n.primeFactors.powerset,
      |((S.filter (fun k => (∏ p ∈ J, p) ∣ k)).card : ℝ) -
        (b - a) / ((∏ p ∈ J, p : ℕ) : ℝ)| ≤ 1 := by
    intro J hJ
    have hsub := Finset.mem_powerset.mp hJ
    let d := ∏ p ∈ J, p
    have hd_pos : 0 < d := Finset.prod_pos fun p hp =>
      (Nat.prime_of_mem_primeFactors (hsub hp)).pos
    have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
    rw [card_multiples_Ioc ⌊a⌋₊ ⌊b⌋₊ d hd_pos]
    have hle_div : ⌊a⌋₊ / d ≤ ⌊b⌋₊ / d := Nat.div_le_div_right (Nat.floor_mono hab)
    rw [Nat.cast_sub hle_div]
    have hfa : (⌊a⌋₊ / d : ℕ) = ⌊a / d⌋₊ := by
      have h1 : (⌊a⌋₊ : ℝ) / d ≤ a / d := div_le_div_of_nonneg_right (Nat.floor_le ha_pos.le) hd_rpos.le
      apply le_antisymm
      · rw [Nat.le_floor_iff (by positivity)]
        calc ((⌊a⌋₊ / d : ℕ) : ℝ) ≤ (⌊a⌋₊ : ℝ) / d := Nat.cast_div_le
          _ ≤ a / d := h1
      · rw [Nat.le_div_iff_mul_le hd_pos]
        rw [Nat.le_floor_iff ha_pos.le]
        push_cast
        have hfl : (⌊a / (d : ℝ)⌋₊ : ℝ) ≤ a / (d : ℝ) := Nat.floor_le (by positivity)
        have := (le_div_iff₀ hd_rpos).mp hfl
        linarith
    have hfb : (⌊b⌋₊ / d : ℕ) = ⌊b / d⌋₊ := by
      have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
      have h1 : (⌊b⌋₊ : ℝ) / d ≤ b / d := div_le_div_of_nonneg_right (Nat.floor_le hb_pos.le) hd_rpos.le
      apply le_antisymm
      · rw [Nat.le_floor_iff (by positivity)]
        calc ((⌊b⌋₊ / d : ℕ) : ℝ) ≤ (⌊b⌋₊ : ℝ) / d := Nat.cast_div_le
          _ ≤ b / d := h1
      · rw [Nat.le_div_iff_mul_le hd_pos]
        rw [Nat.le_floor_iff hb_pos.le]
        push_cast
        have hfl : (⌊b / (d : ℝ)⌋₊ : ℝ) ≤ b / (d : ℝ) := Nat.floor_le (by positivity)
        have := (le_div_iff₀ hd_rpos).mp hfl
        linarith
    rw [hfa, hfb]
    have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
    have h1a : (⌊a / d⌋₊ : ℝ) ≤ a / d := Nat.floor_le (div_nonneg ha_pos.le hd_rpos.le)
    have h2a : a / d - 1 < (⌊a / d⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (a / d)]
    have h1b : (⌊b / d⌋₊ : ℝ) ≤ b / d := Nat.floor_le (div_nonneg hb_pos.le hd_rpos.le)
    have h2b : b / d - 1 < (⌊b / d⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (b / d)]
    have hsubd : (b - a) / ((∏ p ∈ J, p : ℕ) : ℝ) = b / (d : ℝ) - a / (d : ℝ) := sub_div b a (d : ℝ)
    rw [abs_le, hsubd]
    constructor <;> linarith
  have hmain_lb :
      (b - a) * (2 : ℝ)⁻¹ ^ n.primeFactors.card - (2 : ℝ) ^ n.primeFactors.card ≤
        ((S.filter (fun k => Nat.Coprime k n)).card : ℝ) := by
    rw [hcnt_eq]
    have hsplit :
        ∑ J ∈ n.primeFactors.powerset,
            (-1 : ℝ) ^ J.card * ((S.filter (fun k => (∏ p ∈ J, p) ∣ k)).card : ℝ) =
        ∑ J ∈ n.primeFactors.powerset,
            (-1 : ℝ) ^ J.card * ((b - a) / ((∏ p ∈ J, p : ℕ) : ℝ)) +
        ∑ J ∈ n.primeFactors.powerset,
            (-1 : ℝ) ^ J.card *
              (((S.filter (fun k => (∏ p ∈ J, p) ∣ k)).card : ℝ) -
                (b - a) / ((∏ p ∈ J, p : ℕ) : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun J _ => by ring
    rw [hsplit]
    have hsum_main :
        ∑ J ∈ n.primeFactors.powerset,
            (-1 : ℝ) ^ J.card * ((b - a) / ((∏ p ∈ J, p : ℕ) : ℝ)) =
        (b - a) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
      have hp :
          ∏ p ∈ n.primeFactors, (1 + (-(p : ℝ)⁻¹)) =
          ∑ J ∈ n.primeFactors.powerset, ∏ p ∈ J, (-(p : ℝ)⁻¹) := by
        simpa only [Finset.prod_const, one_pow, one_mul, mul_one, add_comm] using
          Finset.prod_add (fun p : ℕ => -(p : ℝ)⁻¹) (fun _ : ℕ => (1 : ℝ)) n.primeFactors
      rw [show (∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹)) =
            ∏ p ∈ n.primeFactors, (1 + (-(p : ℝ)⁻¹)) from
          Finset.prod_congr rfl fun _ _ => sub_eq_add_neg _ _,
          hp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [Finset.prod_neg, Finset.prod_inv_distrib, Nat.cast_prod]
      ring
    have hprod_lb : (2 : ℝ)⁻¹ ^ n.primeFactors.card ≤
        ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
      calc (2 : ℝ)⁻¹ ^ n.primeFactors.card
          = ∏ _p ∈ n.primeFactors, (2 : ℝ)⁻¹ := by simp
        _ ≤ ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
            refine Finset.prod_le_prod (fun _ _ => by positivity) fun p hp => ?_
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
              exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
            have : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
            linarith
    have herr :
        -(2 : ℝ) ^ n.primeFactors.card ≤
          ∑ J ∈ n.primeFactors.powerset,
            (-1 : ℝ) ^ J.card *
              (((S.filter (fun k => (∏ p ∈ J, p) ∣ k)).card : ℝ) -
                (b - a) / ((∏ p ∈ J, p : ℕ) : ℝ)) := by
      have : ∑ J ∈ n.primeFactors.powerset, (-1 : ℝ) ≤
          ∑ J ∈ n.primeFactors.powerset,
            (-1 : ℝ) ^ J.card *
              (((S.filter (fun k => (∏ p ∈ J, p) ∣ k)).card : ℝ) -
                (b - a) / ((∏ p ∈ J, p : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun J hJ => ?_
        have hbd := hmult_lb J hJ
        have habs : |(-1 : ℝ) ^ J.card *
              (((S.filter (fun k => (∏ p ∈ J, p) ∣ k)).card : ℝ) -
                (b - a) / ((∏ p ∈ J, p : ℕ) : ℝ))| ≤ 1 := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          exact hbd
        exact neg_le_of_abs_le habs
      simpa [Finset.card_powerset] using this
    rw [hsum_main]
    have hmul : (b - a) * (2 : ℝ)⁻¹ ^ n.primeFactors.card ≤
        (b - a) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left hprod_lb (by linarith)
    linarith
  have h2pow := two_pow_primeFactors_le n hn_pos
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ n.primeFactors.card := by positivity
  have hinv_lb : (64 * qrt n)⁻¹ ≤ (2 : ℝ)⁻¹ ^ n.primeFactors.card := by
    rw [inv_pow]
    exact inv_anti₀ h2pow_pos h2pow
  have hpos_card : (0 : ℝ) < ((S.filter (fun k => Nat.Coprime k n)).card : ℝ) := by
    have h1 : (b - a) * (64 * qrt n)⁻¹ - 64 * qrt n ≤
        (b - a) * (2 : ℝ)⁻¹ ^ n.primeFactors.card - (2 : ℝ) ^ n.primeFactors.card := by
      have := mul_le_mul_of_nonneg_left hinv_lb (by linarith : 0 ≤ b - a)
      linarith
    have h2 : (0 : ℝ) < (b - a) * (64 * qrt n)⁻¹ - 64 * qrt n := by
      rw [hba]
      have heq : (1 / 100 : ℝ) * qrt n ^ 3 * (64 * qrt n)⁻¹ - 64 * qrt n =
          qrt n * (qrt n / 6400 - 64) := by field_simp [hqrt_pos.ne']; ring
      rw [heq]
      exact mul_pos hqrt_pos (by linarith)
    linarith
  have hne : (S.filter (fun k => Nat.Coprime k n)).Nonempty :=
    Finset.card_pos.mp (by exact_mod_cast hpos_card)
  obtain ⟨k, hk⟩ := hne
  obtain ⟨hkS, hkcop⟩ := Finset.mem_filter.mp hk
  obtain ⟨hka, hkb⟩ := Finset.mem_Ioc.mp hkS
  refine ⟨k, hkcop, ?_, ?_⟩
  · have : (⌊a⌋₊ : ℝ) < (k : ℝ) := by exact_mod_cast hka
    have : a < (⌊a⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one a
    have h1 : (⌊a⌋₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hka
    dsimp [a] at *
    linarith
  · have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
    exact le_trans (by exact_mod_cast hkb) (Nat.floor_le hb_pos.le)

/-! ## Section 5: Smooth bump `omega`, basis functions `b n`, and Lemma 2.C -/

noncomputable def omegaBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

noncomputable def omega (t : ℝ) : ℝ := omegaBump t

lemma omega_contDiff : ContDiff ℝ (⊤ : ℕ∞) omega :=
  omegaBump.contDiff

lemma omega_nonneg (t : ℝ) : 0 ≤ omega t :=
  omegaBump.nonneg

lemma omega_le_one (t : ℝ) : omega t ≤ 1 :=
  omegaBump.le_one

lemma omega_zero : omega 0 = 1 :=
  omegaBump.one_of_mem_closedBall (by simp [omegaBump])

lemma omega_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ |t|) : omega t = 0 :=
  omegaBump.zero_of_le_dist (by simpa [omegaBump, Real.dist_eq] using ht)

lemma iteratedDeriv_eq_zero_of_locally_zero {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ∀ x ∈ U, f x = 0) : ∀ r : ℕ, ∀ x ∈ U, iteratedDeriv r f x = 0
  | 0, x, hx => by simp [hf x hx]
  | r + 1, x, hx => by
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv r f =ᶠ[nhds x] 0 :=
      Filter.eventually_of_mem (hU.mem_nhds hx) (iteratedDeriv_eq_zero_of_locally_zero hU hf r)
    rw [hev.deriv_eq]
    simp

lemma exists_omega_deriv_bound (r : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖iteratedDeriv r omega t‖ ≤ M := by
  have hcont : Continuous (fun t : ℝ => ‖iteratedDeriv r omega t‖) :=
    (omega_contDiff.continuous_iteratedDeriv (m := r) (by exact_mod_cast le_top)).norm
  have hne : (Set.Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨t0, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont.continuousOn
  refine ⟨‖iteratedDeriv r omega t0‖, norm_nonneg _, fun t => ?_⟩
  by_cases ht : |t| ≤ 1
  · exact hmax (abs_le.mp ht)
  · push Not at ht
    have hz : iteratedDeriv r omega t = 0 :=
      iteratedDeriv_eq_zero_of_locally_zero
        (isOpen_lt continuous_const continuous_abs)
        (fun x hx => omega_eq_zero_of_one_le hx.le) r t ht
    rw [hz, norm_zero]
    exact norm_nonneg _

lemma iteratedDeriv_comp_sub_const {f : ℝ → ℝ} (c : ℝ) :
    ∀ r : ℕ, ∀ x : ℝ, iteratedDeriv r (fun t => f (t - c)) x = iteratedDeriv r f (x - c)
  | 0, x => by simp
  | r + 1, x => by
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv r (fun t => f (t - c)) = fun t => iteratedDeriv r f (t - c) :=
      funext (iteratedDeriv_comp_sub_const c r)
    rw [hfun]
    exact deriv_comp_sub_const (iteratedDeriv r f) c x

def N1 : ℕ := 2 ^ 48 * 10 ^ 8 + 1

lemma qrt_ge_of_N1_le {n : ℕ} (hn : N1 ≤ n) : (409600 : ℝ) < qrt n := by
  have h1 : (409600 : ℝ) ^ 4 < (n : ℝ) := by
    have : 409600 ^ 4 < n := by
      unfold N1 at hn
      omega
    exact_mod_cast this
  rw [← qrt_pow_four n] at h1
  by_contra hle
  push Not at hle
  have := pow_le_pow_left₀ (qrt_nonneg n) hle 4
  linarith

noncomputable def kSeq (n : ℕ) : ℕ :=
  if h : N1 ≤ n then (exists_coprime_in_interval n h).choose else 0

lemma kSeq_spec {n : ℕ} (hn : N1 ≤ n) :
    Nat.Coprime (kSeq n) n ∧
      (1 / 4 : ℝ) * n - (101 / 100) * qrt n ^ 3 < (kSeq n : ℝ) ∧
      (kSeq n : ℝ) ≤ (1 / 4 : ℝ) * n - qrt n ^ 3 := by
  simpa [kSeq, hn] using (exists_coprime_in_interval n hn).choose_spec

noncomputable def xSeq (n : ℕ) : ℝ := (kSeq n : ℝ) / n

lemma xSeq_bounds {n : ℕ} (hn : N1 ≤ n) :
    (qrt n)⁻¹ ≤ 1 / 4 - xSeq n ∧
      1 / 4 - xSeq n ≤ (101 / 100) * (qrt n)⁻¹ := by
  have hsp := kSeq_spec hn
  have hq : 0 < qrt n := lt_trans (by norm_num) (qrt_ge_of_N1_le hn)
  have hn_pos : (0 : ℝ) < n := by rw [← qrt_pow_four n]; positivity
  unfold xSeq
  have heq : 1 / 4 - (kSeq n : ℝ) / n = ((1 / 4 : ℝ) * n - kSeq n) / n := by
    field_simp [hn_pos.ne']
  rw [heq]
  have h1 : qrt n ^ 3 / n = (qrt n)⁻¹ := by
    rw [← qrt_pow_four n]; field_simp [hq.ne']
  constructor
  · rw [← h1]
    exact div_le_div_of_nonneg_right (by linarith [hsp.2.2]) hn_pos.le
  · rw [mul_comm, ← mul_div_assoc, ← show (101 / 100 : ℝ) * qrt n ^ 3 / n =
        (101 / 100) * (qrt n)⁻¹ by rw [mul_div_assoc, h1]]
    exact div_le_div_of_nonneg_right (by linarith [hsp.2.1]) hn_pos.le

lemma xSeq_in_range {n : ℕ} (hn : N1 ≤ n) : 1 / 5 < xSeq n ∧ xSeq n < 1 / 4 := by
  have hxb := xSeq_bounds hn
  have hq := qrt_ge_of_N1_le hn
  have hq_inv_pos : 0 < (qrt n)⁻¹ := by positivity
  have hq_inv_lt : (qrt n)⁻¹ < 1 / 10000 := by
    rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
    linarith
  constructor <;> linarith

lemma kSeq_le_n {n : ℕ} (hn : N1 ≤ n) : kSeq n ≤ n := by
  have hn_pos : (0 : ℝ) < n := by
    have : 0 < n := by unfold N1 at hn; omega
    exact_mod_cast this
  have hlt : (kSeq n : ℝ) / n < 1 := lt_trans (xSeq_in_range hn).2 (by norm_num)
  have hle : (kSeq n : ℝ) ≤ (n : ℝ) := le_of_lt ((div_lt_one hn_pos).mp hlt)
  exact_mod_cast hle

lemma inv_cube_le_frac_qrt {n : ℕ} (hn : N1 ≤ n) :
    (n : ℝ)⁻¹ ^ 3 ≤ (1 / 100 : ℝ) * (qrt n)⁻¹ := by
  have hq := qrt_ge_of_N1_le hn
  have hq_pos : 0 < qrt n := by linarith
  have hn_pos : (0 : ℝ) < n := by rw [← qrt_pow_four n]; positivity
  rw [← qrt_pow_four n, inv_pow, ← pow_mul]
  rw [inv_le_comm₀ (by positivity) (by positivity)]
  have : 100 * qrt n ≤ qrt n ^ 12 := by
    have h1 : (100 : ℝ) ≤ qrt n ^ 11 := by
      have : (2 : ℝ) ≤ qrt n := by linarith
      calc (100 : ℝ) ≤ (2 : ℝ) ^ 11 := by norm_num
        _ ≤ qrt n ^ 11 := pow_le_pow_left₀ (by norm_num) this 11
    calc 100 * qrt n ≤ qrt n ^ 11 * qrt n := mul_le_mul_of_nonneg_right h1 hq_pos.le
      _ = qrt n ^ 12 := by ring
  calc (1 / 100 * (qrt n)⁻¹)⁻¹ = 100 * qrt n := by field_simp [hq_pos.ne']
    _ ≤ qrt n ^ 12 := this

noncomputable def b (n : ℕ) (t : ℝ) : ℝ :=
  omega ((n : ℝ) ^ 3 * (t - xSeq n))

lemma b_contDiff (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (b n) := by
  unfold b
  exact omega_contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

lemma b_nonneg (n : ℕ) (t : ℝ) : 0 ≤ b n t :=
  omega_nonneg _

lemma b_le_one (n : ℕ) (t : ℝ) : b n t ≤ 1 :=
  omega_le_one _

lemma norm_iteratedFDeriv_b_le (n r : ℕ) (M : ℝ)
    (hM : ∀ t : ℝ, ‖iteratedDeriv r omega t‖ ≤ M) (x : ℝ) :
    ‖iteratedFDeriv ℝ r (b n) x‖ ≤ (n : ℝ) ^ (3 * r) * M := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hfun : b n = fun t => (fun y => omega (y - (n : ℝ) ^ 3 * xSeq n)) ((n : ℝ) ^ 3 * t) := by
    funext t; unfold b; congr 1; ring
  have hcd : ContDiff ℝ r (fun y : ℝ => omega (y - (n : ℝ) ^ 3 * xSeq n)) :=
    (omega_contDiff.of_le (by exact_mod_cast le_top)).comp (contDiff_id.sub contDiff_const)
  rw [hfun, iteratedDeriv_comp_const_mul hcd ((n : ℝ) ^ 3)]
  dsimp only
  rw [iteratedDeriv_comp_sub_const ((n : ℝ) ^ 3 * xSeq n) r ((n : ℝ) ^ 3 * x)]
  rw [norm_mul, norm_pow, Real.norm_of_nonneg (by positivity), ← pow_mul]
  exact mul_le_mul_of_nonneg_left (hM _) (by positivity)

lemma b_support_lt {n : ℕ} (hn : N1 ≤ n) {t : ℝ} (ht : b n t ≠ 0) :
    |t - xSeq n| < (n : ℝ)⁻¹ ^ 3 := by
  have hn_pos : (0 : ℝ) < n := by
    have : 0 < n := by unfold N1 at hn; omega
    exact_mod_cast this
  by_contra hge
  push Not at hge
  have h1 : 1 ≤ |(n : ℝ) ^ 3 * (t - xSeq n)| := by
    rw [abs_mul, abs_of_pos (by positivity)]
    calc (1 : ℝ) = (n : ℝ) ^ 3 * (n : ℝ)⁻¹ ^ 3 := by rw [← mul_pow]; field_simp [hn_pos.ne']
      _ ≤ (n : ℝ) ^ 3 * |t - xSeq n| := mul_le_mul_of_nonneg_left hge (by positivity)
  exact ht (omega_eq_zero_of_one_le h1)

lemma L_b_self {n : ℕ} (hn : N1 ≤ n) :
    L n (b n) = (-1 : ℝ) ^ kSeq n * lam n (kSeq n) := by
  unfold L
  have hn_pos : 0 < n := by unfold N1 at hn; omega
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hk_mem : kSeq n ∈ Finset.range (n + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (kSeq_le_n hn))
  rw [Finset.sum_eq_single (kSeq n)]
  · simp [b, xSeq, omega_zero]
  · intro j _ hjk
    have hzero : b n ((j : ℝ) / n) = 0 := by
      by_contra hne
      have hlt := b_support_lt hn hne
      have hdiff : |(j : ℝ) / n - xSeq n| = |(j : ℝ) - (kSeq n : ℝ)| / n := by
        unfold xSeq; rw [← sub_div, abs_div, abs_of_pos hn_rpos]
      have hge1 : (1 : ℝ) ≤ |(j : ℝ) - (kSeq n : ℝ)| := by
        have hne' : (j : ℤ) - (kSeq n : ℤ) ≠ 0 := by omega
        have : (1 : ℤ) ≤ |(j : ℤ) - (kSeq n : ℤ)| := Int.one_le_abs hne'
        exact_mod_cast this
      have h1 : (n : ℝ)⁻¹ ≤ |(j : ℝ) / n - xSeq n| := by
        rw [hdiff, inv_eq_one_div]
        exact div_le_div_of_nonneg_right hge1 hn_rpos.le
      have h2 : (n : ℝ)⁻¹ ^ 3 ≤ (n : ℝ)⁻¹ := by
        have hle : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn_pos)
        have hnn : 0 ≤ (n : ℝ)⁻¹ := by positivity
        nlinarith [sq_nonneg ((n : ℝ)⁻¹)]
      linarith
    rw [hzero, mul_zero]
  · intro habs; exact absurd hk_mem habs

lemma b_eval_grid_eq_zero {n m j : ℕ} (hn : N1 ≤ n) (hm : 0 < m)
    (hmn : m < 2 * n) (hne : m ≠ n) : b n ((j : ℝ) / m) = 0 := by
  have hn_pos : 0 < n := by unfold N1 at hn; omega
  have hn_gt2 : (2 : ℝ) < n := by
    have : 2 < n := by unfold N1 at hn; omega
    exact_mod_cast this
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  by_contra hbn
  have hlt := b_support_lt hn hbn
  have hnot_eq : j * n ≠ kSeq n * m := by
    intro heq
    have hdvd : n ∣ kSeq n * m := ⟨j, by linarith⟩
    have hnd : n ∣ m := (kSeq_spec hn).1.symm.dvd_of_dvd_mul_left hdvd
    obtain ⟨q, rfl⟩ := hnd
    rcases q with _ | _ | q
    · simp at hm
    · simp at hne
    · have : 2 * n ≤ n * (q + 1 + 1) := by nlinarith
      omega
  have hge1 : (1 : ℝ) ≤ |(j : ℝ) * n - (kSeq n : ℝ) * m| := by
    have hne' : (j : ℤ) * n - (kSeq n : ℤ) * m ≠ 0 := by
      intro hz; apply hnot_eq; exact_mod_cast sub_eq_zero.mp hz
    have := Int.one_le_abs hne'
    exact_mod_cast this
  have hdiff : |(j : ℝ) / m - xSeq n| = |(j : ℝ) * n - (kSeq n : ℝ) * m| / (m * n) := by
    unfold xSeq
    have : (j : ℝ) / m - (kSeq n : ℝ) / n = ((j : ℝ) * n - (kSeq n : ℝ) * m) / (m * n) := by
      field_simp [hm_rpos.ne', hn_rpos.ne']
    rw [this, abs_div, abs_of_pos (mul_pos hm_rpos hn_rpos)]
  have hmn_lt : (m : ℝ) * n < (n : ℝ) ^ 3 := by
    have hm_r : (m : ℝ) < 2 * n := by exact_mod_cast hmn
    calc (m : ℝ) * n < (2 * (n : ℝ)) * n := mul_lt_mul_of_pos_right hm_r hn_rpos
      _ = 2 * (n : ℝ) ^ 2 := by ring
      _ < (n : ℝ) * (n : ℝ) ^ 2 := mul_lt_mul_of_pos_right hn_gt2 (sq_pos_of_pos hn_rpos)
      _ = (n : ℝ) ^ 3 := by ring
  have hgt : (n : ℝ)⁻¹ ^ 3 < |(j : ℝ) / m - xSeq n| := by
    rw [hdiff, inv_pow, inv_eq_one_div]
    calc 1 / (n : ℝ) ^ 3 < 1 / ((m : ℝ) * n) :=
          one_div_lt_one_div_of_lt (mul_pos hm_rpos hn_rpos) hmn_lt
      _ ≤ |(j : ℝ) * n - (kSeq n : ℝ) * m| / (m * n) :=
          div_le_div_of_nonneg_right hge1 (mul_pos hm_rpos hn_rpos).le
  linarith

lemma L_b_eq_zero {n m : ℕ} (hn : N1 ≤ n) (hm : 0 < m)
    (hmn : m < 2 * n) (hne : m ≠ n) : L m (b n) = 0 := by
  unfold L
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [b_eval_grid_eq_zero hn hm hmn hne, mul_zero]

/-! ## Section 6: Lemmas 2.D, 2.Z, and explicit threshold `N` -/

noncomputable def gamma : ℝ := alpha * (1182 / 10000)

lemma gamma_pos : 0 < gamma := by
  unfold gamma; linarith [alpha_pos]

noncomputable def delta0 : ℝ := min gamma (alpha / 20)

lemma delta0_pos : 0 < delta0 := by
  unfold delta0
  exact lt_min gamma_pos (by linarith [alpha_pos])

lemma h_xSeq_le {n : ℕ} (hn : N1 ≤ n) :
    h (xSeq n) ≤ h (1 / 4) + (21 / 20) * alpha * (qrt n)⁻¹ := by
  have hxb := xSeq_bounds hn
  have hq := qrt_ge_of_N1_le hn
  have ht0 : 0 ≤ 1 / 4 - xSeq n := le_trans (by positivity) hxb.1
  have ht1 : 1 / 4 - xSeq n ≤ 1 / 1000 := by
    have : (101 / 100 : ℝ) * (qrt n)⁻¹ ≤ 1 / 1000 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    linarith [hxb.2]
  have hle := h_sub_le ht0 ht1
  have hsub : 1 / 4 - (1 / 4 - xSeq n) = xSeq n := by ring
  rw [hsub] at hle
  have hmul : (103 / 100 : ℝ) * alpha * (1 / 4 - xSeq n) ≤
      (21 / 20) * alpha * (qrt n)⁻¹ := by
    have := mul_le_mul_of_nonneg_left hxb.2 (by linarith [alpha_pos] : 0 ≤ (103 / 100 : ℝ) * alpha)
    nlinarith [alpha_pos, show (0 : ℝ) ≤ (qrt n)⁻¹ by positivity]
  linarith

lemma h_supp_b_ge {n : ℕ} (hn : N1 ≤ n) {t : ℝ} (ht : b n t ≠ 0) :
    h (1 / 4) + (99 / 100) * alpha * (qrt n)⁻¹ ≤ h t := by
  have hlt := b_support_lt hn ht
  have hxb := xSeq_bounds hn
  have hinv := inv_cube_le_frac_qrt hn
  have hq := qrt_ge_of_N1_le hn
  have ht_ge : (99 / 100 : ℝ) * (qrt n)⁻¹ ≤ 1 / 4 - t := by
    have := (abs_lt.mp hlt).2
    linarith
  have ht_le : 1 / 4 - t ≤ 1 / 5 := by
    have h1 := (abs_lt.mp hlt).1
    have h2 : (101 / 100 : ℝ) * (qrt n)⁻¹ + (1 / 100 : ℝ) * (qrt n)⁻¹ ≤ 1 / 5 := by
      have : (qrt n)⁻¹ ≤ 1 / 10000 := by
        rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
      linarith
    linarith
  have hge := h_sub_ge (le_trans (by positivity) ht_ge) ht_le
  have hsub : 1 / 4 - (1 / 4 - t) = t := by ring
  rw [hsub] at hge
  have hmul : (99 / 100 : ℝ) * alpha * (qrt n)⁻¹ ≤ alpha * (1 / 4 - t) := by
    have := mul_le_mul_of_nonneg_left ht_ge alpha_pos.le
    linarith
  linarith

lemma abs_L_b_self_ge {m : ℕ} (hm : N1 ≤ m) :
    ((m + 1 : ℕ) : ℝ)⁻¹ * Real.exp (-(m : ℝ) * h (1 / 4) - (21 / 20) * alpha * qrt m ^ 3) ≤
      |L m (b m)| := by
  have hm_pos : 0 < m := by unfold N1 at hm; omega
  have hq_pos : 0 < qrt m := lt_trans (by norm_num) (qrt_ge_of_N1_le hm)
  rw [L_b_self hm, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (lam_nonneg m (kSeq m))]
  have h2a := (lemma_2A m (kSeq m) hm_pos (kSeq_le_n hm)).1
  have hhm := h_xSeq_le hm
  have hexp_le :
      -(m : ℝ) * h (1 / 4) - (21 / 20) * alpha * qrt m ^ 3 ≤
        -(m : ℝ) * h (xSeq m) := by
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hm_eq : (m : ℝ) * (qrt m)⁻¹ = qrt m ^ 3 := by
      rw [← qrt_pow_four m]; field_simp [hq_pos.ne']
    have := mul_le_mul_of_nonneg_left hhm hm_nn
    rw [mul_add, show (m : ℝ) * ((21 / 20 : ℝ) * alpha * (qrt m)⁻¹) =
        (21 / 20 : ℝ) * alpha * ((m : ℝ) * (qrt m)⁻¹) by ring, hm_eq] at this
    linarith
  calc ((m + 1 : ℕ) : ℝ)⁻¹ * Real.exp (-(m : ℝ) * h (1 / 4) - (21 / 20) * alpha * qrt m ^ 3)
      ≤ ((m + 1 : ℕ) : ℝ)⁻¹ * Real.exp (-(m : ℝ) * h (xSeq m)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
    _ ≤ lam m (kSeq m) := h2a

lemma abs_L_b_div_le {m n : ℕ} (hn : N1 ≤ n) (hnm : n < m) :
    |L m (b n) / L m (b m)| ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-gamma * qrt m ^ 3) := by
  have hm : N1 ≤ m := le_trans hn hnm.le
  have hm_pos : 0 < m := by unfold N1 at hm; omega
  by_cases h2n : m < 2 * n
  · rw [L_b_eq_zero hn hm_pos h2n hnm.ne', zero_div, abs_zero]
    positivity
  push Not at h2n
  have hqn_pos : 0 < qrt n := lt_trans (by norm_num) (qrt_ge_of_N1_le hn)
  have hqm_pos : 0 < qrt m := lt_trans (by norm_num) (qrt_ge_of_N1_le hm)
  have hq_ratio : (118 / 100 : ℝ) * qrt n ≤ qrt m := by
    have h4 : ((118 / 100 : ℝ) * qrt n) ^ 4 ≤ qrt m ^ 4 := by
      rw [mul_pow, qrt_pow_four, qrt_pow_four]
      have hm_ge : (2 : ℝ) * n ≤ m := by exact_mod_cast h2n
      have hc : (118 / 100 : ℝ) ^ 4 ≤ 2 := by norm_num
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact le_of_pow_le_pow_left₀ (by norm_num) hqm_pos.le h4
  have hnum_le :
      |L m (b n)| ≤ ((m + 1 : ℕ) : ℝ) *
        Real.exp (-(m : ℝ) * h (1 / 4) - (99 / 100) * alpha * (m : ℝ) * (qrt n)⁻¹) := by
    unfold L
    calc |∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * lam m j * b n ((j : ℝ) / m)|
        ≤ ∑ j ∈ Finset.range (m + 1), |(-1 : ℝ) ^ j * lam m j * b n ((j : ℝ) / m)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range (m + 1),
            Real.exp (-(m : ℝ) * h (1 / 4) - (99 / 100) * alpha * (m : ℝ) * (qrt n)⁻¹) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (lam_nonneg m j), abs_of_nonneg (b_nonneg n _)]
          by_cases hz : b n ((j : ℝ) / m) = 0
          · rw [hz, mul_zero]; positivity
          · have h2a := (lemma_2A m j hm_pos hjm).2
            have hht := h_supp_b_ge hn hz
            have hexp : -(m : ℝ) * h ((j : ℝ) / m) ≤
                -(m : ℝ) * h (1 / 4) - (99 / 100) * alpha * (m : ℝ) * (qrt n)⁻¹ := by
              have := mul_le_mul_of_nonneg_left hht (Nat.cast_nonneg m)
              linarith
            calc lam m j * b n ((j : ℝ) / m)
                ≤ lam m j * 1 := mul_le_mul_of_nonneg_left (b_le_one n _) (lam_nonneg m j)
              _ = lam m j := mul_one _
              _ ≤ Real.exp (-(m : ℝ) * h ((j : ℝ) / m)) := h2a
              _ ≤ Real.exp (-(m : ℝ) * h (1 / 4) - (99 / 100) * alpha * (m : ℝ) * (qrt n)⁻¹) :=
                  Real.exp_le_exp.mpr hexp
      _ = ((m + 1 : ℕ) : ℝ) *
            Real.exp (-(m : ℝ) * h (1 / 4) - (99 / 100) * alpha * (m : ℝ) * (qrt n)⁻¹) := by
          simp
  have hden_ge := abs_L_b_self_ge hm
  have hden_pos : 0 < |L m (b m)| := lt_of_lt_of_le (by positivity) hden_ge
  rw [abs_div, div_le_iff₀ hden_pos]
  calc |L m (b n)|
      ≤ ((m + 1 : ℕ) : ℝ) *
          Real.exp (-(m : ℝ) * h (1 / 4) - (99 / 100) * alpha * (m : ℝ) * (qrt n)⁻¹) := hnum_le
    _ ≤ ((m + 1 : ℕ) : ℝ) *
          Real.exp (-(m : ℝ) * h (1 / 4) - (99 / 100) * (118 / 100) * alpha * qrt m ^ 3) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hmr : (118 / 100 : ℝ) * qrt m ^ 3 ≤ (m : ℝ) * (qrt n)⁻¹ := by
          rw [← qrt_pow_four m, ← div_eq_mul_inv, le_div_iff₀ hqn_pos]
          calc (118 / 100 : ℝ) * qrt m ^ 3 * qrt n
              = qrt m ^ 3 * ((118 / 100 : ℝ) * qrt n) := by ring
            _ ≤ qrt m ^ 3 * qrt m := mul_le_mul_of_nonneg_left hq_ratio (by positivity)
            _ = qrt m ^ 4 := by ring
        nlinarith [alpha_pos]
    _ = ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-gamma * qrt m ^ 3) *
          (((m + 1 : ℕ) : ℝ)⁻¹ *
            Real.exp (-(m : ℝ) * h (1 / 4) - (21 / 20) * alpha * qrt m ^ 3)) := by
        have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hexp_eq :
            -(m : ℝ) * h (1 / 4) - (99 / 100) * (118 / 100) * alpha * qrt m ^ 3 =
            (-gamma * qrt m ^ 3) +
              (-(m : ℝ) * h (1 / 4) - (21 / 20) * alpha * qrt m ^ 3) := by
          unfold gamma; ring
        rw [hexp_eq, Real.exp_add]
        field_simp [hm1_ne]
    _ ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-gamma * qrt m ^ 3) * |L m (b m)| :=
        mul_le_mul_of_nonneg_left hden_ge (by positivity)

lemma exp_neg_delta0_bound (m K : ℕ) (hm : 0 < m) :
    Real.exp (-delta0 * qrt m ^ 3) ≤
      (K.factorial : ℝ) / (delta0 ^ K * qrt m ^ (3 * K)) := by
  have hq_pos : 0 < qrt m := by
    unfold qrt; exact Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm))
  have hx_nn : 0 ≤ delta0 * qrt m ^ 3 := mul_nonneg delta0_pos.le (by positivity)
  have htay := Real.pow_div_factorial_le_exp (delta0 * qrt m ^ 3) hx_nn K
  rw [mul_pow, ← pow_mul] at htay
  rw [show -delta0 * qrt m ^ 3 = -(delta0 * qrt m ^ 3) by ring, Real.exp_neg]
  rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have hfact_pos : (0 : ℝ) < K.factorial := Nat.cast_pos.mpr (Nat.factorial_pos K)
  have hden_pos : 0 < delta0 ^ K * qrt m ^ (3 * K) := by
    exact mul_pos (pow_pos delta0_pos K) (pow_pos hq_pos _)
  calc (1 : ℝ)
      = (K.factorial : ℝ) / (delta0 ^ K * qrt m ^ (3 * K)) *
          ((delta0 ^ K * qrt m ^ (3 * K)) / (K.factorial : ℝ)) := by
        field_simp [hfact_pos.ne', (pow_pos delta0_pos K).ne', (pow_pos hq_pos (3 * K)).ne']
    _ ≤ (K.factorial : ℝ) / (delta0 ^ K * qrt m ^ (3 * K)) *
          Real.exp (delta0 * qrt m ^ 3) :=
        mul_le_mul_of_nonneg_left htay (by positivity)

noncomputable def N : ℕ :=
  max N1 ((Nat.ceil (1920 / delta0 ^ 5) + 1) ^ 4)

lemma N1_le_N : N1 ≤ N := le_max_left _ _

lemma tail_factor_le_half {m : ℕ} (hm : N ≤ m) :
    ((m + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-delta0 * qrt m ^ 3) ≤ 1 / 2 := by
  have hm_pos : 0 < m := by
    have := le_trans N1_le_N hm; unfold N1 at this; omega
  have hq_pos : 0 < qrt m := by
    unfold qrt; exact Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm_pos))
  have hq_ge : (Nat.ceil (1920 / delta0 ^ 5) : ℝ) + 1 ≤ qrt m := by
    refine qrt_ge_of_pow_four_le ?_
    have h1 : (Nat.ceil (1920 / delta0 ^ 5) + 1) ^ 4 ≤ m := le_trans (le_max_right _ _) hm
    exact_mod_cast h1
  have hq_ge1 : (1 : ℝ) ≤ qrt m := by linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil (1920 / delta0 ^ 5))]
  have hq3_ge : 1920 / delta0 ^ 5 ≤ qrt m ^ 3 := by
    have h1 : 1920 / delta0 ^ 5 ≤ qrt m :=
      le_trans (Nat.le_ceil _) (by linarith)
    calc 1920 / delta0 ^ 5 ≤ qrt m := h1
      _ = qrt m * 1 := (mul_one _).symm
      _ ≤ qrt m * qrt m ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hq_pos.le
      _ = qrt m ^ 3 := by ring
  have hm1_le : ((m + 1 : ℕ) : ℝ) ^ 3 ≤ 8 * qrt m ^ 12 := by
    have : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
      push_cast; linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm_pos]
    calc ((m + 1 : ℕ) : ℝ) ^ 3 ≤ (2 * (m : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (by positivity) this 3
      _ = 8 * (m : ℝ) ^ 3 := by ring
      _ = 8 * qrt m ^ 12 := by rw [← qrt_pow_four m]; ring
  have hexp := exp_neg_delta0_bound m 5 hm_pos
  calc ((m + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-delta0 * qrt m ^ 3)
      ≤ (8 * qrt m ^ 12) * ((Nat.factorial 5 : ℝ) / (delta0 ^ 5 * qrt m ^ 15)) :=
        mul_le_mul hm1_le hexp (Real.exp_pos _).le (by positivity)
    _ = 960 / (delta0 ^ 5 * qrt m ^ 3) := by
        have hfact : (Nat.factorial 5 : ℝ) = 120 := by norm_num
        rw [hfact]
        field_simp [hq_pos.ne', (pow_pos delta0_pos 5).ne']
        ring
    _ ≤ 1 / 2 := by
        have hd5 : 0 < delta0 ^ 5 := pow_pos delta0_pos 5
        rw [div_le_div_iff₀ (mul_pos hd5 (pow_pos hq_pos 3)) (by norm_num)]
        have := (div_le_iff₀ hd5).mp hq3_ge
        linarith

/-! ## Section 7: Auxiliary bump `g`, recursive coefficients `cSeq`, and main function `f` -/

noncomputable def t0 : ℝ := Real.sqrt 2 / 10

lemma t0_bounds : 1 / 10 < t0 ∧ t0 < 3 / 20 := by
  unfold t0
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

lemma t0_ne_rat (k m : ℕ) (hm : 0 < m) : t0 ≠ (k : ℝ) / m := by
  intro heq
  unfold t0 at heq
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hrat : Real.sqrt 2 = ((10 * k : ℕ) : ℝ) / (m : ℝ) := by
    push_cast
    have := (eq_div_iff hm_ne).mp heq
    field_simp [hm_ne]
    linarith
  exact irrational_sqrt_two ⟨((10 * k : ℕ) : ℚ) / (m : ℚ), by simpa using hrat.symm⟩

noncomputable def gridPts : Finset ℝ :=
  (Finset.Ico 1 N).biUnion fun m =>
    (Finset.range (m + 1)).image fun k : ℕ => (k : ℝ) / m

lemma gridPts_nonempty : gridPts.Nonempty := by
  refine ⟨0, Finset.mem_biUnion.mpr ⟨1, ?_, Finset.mem_image.mpr ⟨0, by simp, by simp⟩⟩⟩
  refine Finset.mem_Ico.mpr ⟨le_rfl, ?_⟩
  have := N1_le_N; unfold N1 at this; omega

noncomputable def gDist : ℝ :=
  gridPts.inf' gridPts_nonempty (fun p => |t0 - p|)

lemma gDist_pos : 0 < gDist := by
  unfold gDist
  rw [Finset.lt_inf'_iff]
  intro p hp
  obtain ⟨m, hm, hpm⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hpm
  have hm_pos : 0 < m := (Finset.mem_Ico.mp hm).1
  exact abs_pos.mpr (sub_ne_zero.mpr (t0_ne_rat k m hm_pos))

noncomputable def gOut : ℝ := min (1 / 200) (gDist / 2)

lemma gOut_pos : 0 < gOut :=
  lt_min (by norm_num) (by linarith [gDist_pos])

noncomputable def gBump : ContDiffBump t0 :=
  ⟨gOut / 2, gOut, by linarith [gOut_pos], by linarith [gOut_pos]⟩

noncomputable def g (t : ℝ) : ℝ := gBump t

lemma g_contDiff : ContDiff ℝ (⊤ : ℕ∞) g := gBump.contDiff

lemma g_nonneg (t : ℝ) : 0 ≤ g t := gBump.nonneg

lemma g_le_one (t : ℝ) : g t ≤ 1 := gBump.le_one

lemma g_t0 : g t0 = 1 := gBump.one_of_mem_closedBall (by simp [gBump]; linarith [gOut_pos])

lemma g_support_bounds {t : ℝ} (ht : g t ≠ 0) : 1 / 10 < t ∧ t < 3 / 20 := by
  have hdist : dist t t0 < gOut := by
    by_contra hge
    push Not at hge
    exact ht (gBump.zero_of_le_dist hge)
  rw [Real.dist_eq] at hdist
  have hle : gOut ≤ 1 / 200 := min_le_left _ _
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have ht0_lo : (14 / 100 : ℝ) < t0 := by unfold t0; nlinarith
  have ht0_hi : t0 < (142 / 1000 : ℝ) := by unfold t0; nlinarith
  have habs := abs_lt.mp (lt_of_lt_of_le hdist hle)
  constructor <;> linarith

lemma g_eval_grid_eq_zero {m k : ℕ} (hm1 : 1 ≤ m) (hmN : m < N) (hk : k ≤ m) :
    g ((k : ℝ) / m) = 0 := by
  have hmem : ((k : ℝ) / m) ∈ gridPts :=
    Finset.mem_biUnion.mpr ⟨m, Finset.mem_Ico.mpr ⟨hm1, hmN⟩,
      Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩⟩
  have hdg : gDist ≤ |t0 - (k : ℝ) / m| := Finset.inf'_le (fun p => |t0 - p|) hmem
  have hle : gOut ≤ gDist / 2 := min_le_right _ _
  refine gBump.zero_of_le_dist ?_
  change gOut ≤ dist ((k : ℝ) / m) t0
  rw [Real.dist_eq, abs_sub_comm]
  linarith [gDist_pos]

lemma L_g_eq_zero {m : ℕ} (hm1 : 1 ≤ m) (hmN : m < N) : L m g = 0 := by
  unfold L
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [g_eval_grid_eq_zero hm1 hmN (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), mul_zero]

lemma abs_L_g_div_le {m : ℕ} (hm : N ≤ m) :
    |L m g / L m (b m)| ≤ ((m + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-delta0 * qrt m ^ 3) := by
  have hmN1 : N1 ≤ m := le_trans N1_le_N hm
  have hm_pos : 0 < m := by unfold N1 at hmN1; omega
  have hq_ge := qrt_ge_of_N1_le hmN1
  have hq_pos : 0 < qrt m := by linarith
  have hnum : |L m g| ≤
      ((m + 1 : ℕ) : ℝ) * Real.exp (-(m : ℝ) * h (1 / 4) - (alpha / 10) * m) := by
    unfold L
    calc |∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * lam m j * g ((j : ℝ) / m)|
        ≤ ∑ j ∈ Finset.range (m + 1), |(-1 : ℝ) ^ j * lam m j * g ((j : ℝ) / m)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range (m + 1),
            Real.exp (-(m : ℝ) * h (1 / 4) - (alpha / 10) * m) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (lam_nonneg m j), abs_of_nonneg (g_nonneg _)]
          by_cases hz : g ((j : ℝ) / m) = 0
          · rw [hz, mul_zero]; positivity
          · obtain ⟨_, hhi⟩ := g_support_bounds hz
            have hht : h (1 / 4) + alpha / 10 ≤ h ((j : ℝ) / m) := by
              have hge := h_sub_ge (show 0 ≤ 1 / 4 - (j : ℝ) / m by linarith)
                (show 1 / 4 - (j : ℝ) / m ≤ 1 / 5 by
                  obtain ⟨hlo, _⟩ := g_support_bounds hz; linarith)
              rw [show 1 / 4 - (1 / 4 - (j : ℝ) / m) = (j : ℝ) / m by ring] at hge
              nlinarith [alpha_pos]
            have h2a := (lemma_2A m j hm_pos hjm).2
            have hexp : -(m : ℝ) * h ((j : ℝ) / m) ≤
                -(m : ℝ) * h (1 / 4) - (alpha / 10) * m := by
              have := mul_le_mul_of_nonneg_left hht (Nat.cast_nonneg m)
              linarith
            calc lam m j * g ((j : ℝ) / m)
                ≤ lam m j * 1 := mul_le_mul_of_nonneg_left (g_le_one _) (lam_nonneg m j)
              _ = lam m j := mul_one _
              _ ≤ Real.exp (-(m : ℝ) * h ((j : ℝ) / m)) := h2a
              _ ≤ Real.exp (-(m : ℝ) * h (1 / 4) - (alpha / 10) * m) :=
                  Real.exp_le_exp.mpr hexp
      _ = ((m + 1 : ℕ) : ℝ) * Real.exp (-(m : ℝ) * h (1 / 4) - (alpha / 10) * m) := by simp
  have hden := abs_L_b_self_ge hmN1
  have hden_pos : 0 < |L m (b m)| := lt_of_lt_of_le (by positivity) hden
  rw [abs_div, div_le_iff₀ hden_pos]
  have hrate : -delta0 * qrt m ^ 3 ≥ -(alpha / 10) * m + (21 / 20) * alpha * qrt m ^ 3 := by
    have h1 : (21 / 20 : ℝ) * qrt m ^ 3 ≤ (1 / 20 : ℝ) * m := by
      rw [← qrt_pow_four m]
      nlinarith [pow_pos hq_pos 3]
    have h2 : delta0 ≤ alpha / 20 := min_le_right _ _
    have h3 : qrt m ^ 3 ≤ (m : ℝ) := by
      rw [← qrt_pow_four m]
      nlinarith [pow_pos hq_pos 3]
    nlinarith [alpha_pos, delta0_pos]
  have h2le3 : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) ^ 3 := by
    have : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
    nlinarith [sq_nonneg ((m + 1 : ℕ) : ℝ)]
  calc |L m g|
      ≤ ((m + 1 : ℕ) : ℝ) * Real.exp (-(m : ℝ) * h (1 / 4) - (alpha / 10) * m) := hnum
    _ = ((m + 1 : ℕ) : ℝ) ^ 2 *
          Real.exp (-(alpha / 10) * m + (21 / 20) * alpha * qrt m ^ 3) *
          (((m + 1 : ℕ) : ℝ)⁻¹ *
            Real.exp (-(m : ℝ) * h (1 / 4) - (21 / 20) * alpha * qrt m ^ 3)) := by
        have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have : -(m : ℝ) * h (1 / 4) - (alpha / 10) * m =
            (-(alpha / 10) * m + (21 / 20) * alpha * qrt m ^ 3) +
              (-(m : ℝ) * h (1 / 4) - (21 / 20) * alpha * qrt m ^ 3) := by ring
        rw [this, Real.exp_add]
        field_simp [hm1_ne]
    _ ≤ ((m + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-delta0 * qrt m ^ 3) * |L m (b m)| := by
        refine mul_le_mul ?_ hden (by positivity) (by positivity)
        exact mul_le_mul h2le3 (Real.exp_le_exp.mpr hrate) (Real.exp_pos _).le (by positivity)

noncomputable def cSeq : ℕ → ℝ
  | m =>
    if m < N then 0
    else
      -(L m g + ∑ n ∈ (Finset.Ico N m).attach, cSeq n.1 * L m (b n.1)) / L m (b m)
termination_by m => m
decreasing_by
  exact (Finset.mem_Ico.mp n.2).2

lemma cSeq_eq {m : ℕ} (hm : N ≤ m) :
    cSeq m = -(L m g + ∑ n ∈ Finset.Ico N m, cSeq n * L m (b n)) / L m (b m) := by
  rw [cSeq, if_neg (not_lt.mpr hm), Finset.sum_attach (Finset.Ico N m) (fun n => cSeq n * L m (b n))]

lemma L_b_self_ne_zero {m : ℕ} (hm : N ≤ m) : L m (b m) ≠ 0 := by
  have hge := abs_L_b_self_ge (le_trans N1_le_N hm)
  exact abs_pos.mp (lt_of_lt_of_le (by positivity) hge)

lemma abs_cSeq_le_sum {m : ℕ} (hm : N ≤ m) :
    |cSeq m| ≤ ((m + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-delta0 * qrt m ^ 3) +
      ∑ n ∈ Finset.Ico N m, |cSeq n| * |L m (b n) / L m (b m)| := by
  rw [cSeq_eq hm, neg_div, abs_neg, add_div, Finset.sum_div]
  calc |L m g / L m (b m) + ∑ n ∈ Finset.Ico N m, cSeq n * L m (b n) / L m (b m)|
      ≤ |L m g / L m (b m)| + |∑ n ∈ Finset.Ico N m, cSeq n * L m (b n) / L m (b m)| :=
        abs_add_le _ _
    _ ≤ ((m + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-delta0 * qrt m ^ 3) +
          ∑ n ∈ Finset.Ico N m, |cSeq n * L m (b n) / L m (b m)| :=
        add_le_add (abs_L_g_div_le hm) (Finset.abs_sum_le_sum_abs _ _)
    _ = ((m + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-delta0 * qrt m ^ 3) +
          ∑ n ∈ Finset.Ico N m, |cSeq n| * |L m (b n) / L m (b m)| := by
        congr 1
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [mul_div_assoc, abs_mul]

lemma sum_A_le {m : ℕ} (hm : N ≤ m) :
    ∑ n ∈ Finset.Ico N m, |L m (b n) / L m (b m)| ≤
      ((m + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-delta0 * qrt m ^ 3) := by
  have h1 : ∑ n ∈ Finset.Ico N m, |L m (b n) / L m (b m)| ≤
      ∑ _n ∈ Finset.Ico N m, ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-delta0 * qrt m ^ 3) := by
    refine Finset.sum_le_sum fun n hn => ?_
    obtain ⟨hNn, hnm⟩ := Finset.mem_Ico.mp hn
    have hdiv := abs_L_b_div_le (le_trans N1_le_N hNn) hnm
    refine le_trans hdiv ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hle : delta0 ≤ gamma := min_le_left _ _
    nlinarith [pow_nonneg (qrt_nonneg m) 3]
  have hcard : ((Finset.Ico N m).card : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
    rw [Nat.card_Ico]; exact_mod_cast (by omega : m - N ≤ m + 1)
  calc ∑ n ∈ Finset.Ico N m, |L m (b n) / L m (b m)|
      ≤ ((Finset.Ico N m).card : ℝ) *
          (((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-delta0 * qrt m ^ 3)) := by
        simpa using h1
    _ ≤ ((m + 1 : ℕ) : ℝ) *
          (((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-delta0 * qrt m ^ 3)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ((m + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-delta0 * qrt m ^ 3) := by ring

lemma abs_cSeq_le_two : ∀ m : ℕ, |cSeq m| ≤ 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m < N
    · simp [cSeq, hm]
    push Not at hm
    have h1 := abs_cSeq_le_sum hm
    have h2 : ∑ n ∈ Finset.Ico N m, |cSeq n| * |L m (b n) / L m (b m)| ≤
        2 * ∑ n ∈ Finset.Ico N m, |L m (b n) / L m (b m)| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      exact mul_le_mul_of_nonneg_right (ih n (Finset.mem_Ico.mp hn).2) (abs_nonneg _)
    have htail := tail_factor_le_half hm
    have hA := sum_A_le hm
    linarith

lemma abs_cSeq_le {m : ℕ} (hm : N ≤ m) :
    |cSeq m| ≤ 3 * ((m + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-delta0 * qrt m ^ 3) := by
  have h1 := abs_cSeq_le_sum hm
  have h2 : ∑ n ∈ Finset.Ico N m, |cSeq n| * |L m (b n) / L m (b m)| ≤
      2 * ∑ n ∈ Finset.Ico N m, |L m (b n) / L m (b m)| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ =>
      mul_le_mul_of_nonneg_right (abs_cSeq_le_two n) (abs_nonneg _)
  have hA := sum_A_le hm
  linarith

lemma summable_pow_mul_abs_cSeq (k : ℕ) :
    Summable (fun i : ℕ => ((i + N : ℕ) : ℝ) ^ (3 * k) * |cSeq (i + N)|) := by
  let K : ℕ := 4 * k + 7
  let C : ℝ := 24 * (K.factorial : ℝ) / delta0 ^ K
  have hdom : Summable (fun i : ℕ => C * (((i + N : ℕ) : ℝ) ^ 2)⁻¹) := by
    have hp : Summable (fun m : ℕ => ((m : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num)
    exact (hp.comp_injective (add_left_injective N)).mul_left C
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun i => ?_) hdom
  have hm : N ≤ i + N := Nat.le_add_left N i
  have hm_pos : 0 < i + N := by
    have := le_trans N1_le_N hm; unfold N1 at this; omega
  have hq_pos : 0 < qrt (i + N) := by
    unfold qrt; exact Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm_pos))
  have hq_ge1 : (1 : ℝ) ≤ qrt (i + N) := by
    have := qrt_ge_of_N1_le (le_trans N1_le_N hm); linarith
  have hc := abs_cSeq_le hm
  have hm1_le : ((i + N + 1 : ℕ) : ℝ) ^ 3 ≤ 8 * ((i + N : ℕ) : ℝ) ^ 3 := by
    have : ((i + N + 1 : ℕ) : ℝ) ≤ 2 * ((i + N : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((i + N : ℕ) : ℝ) := by exact_mod_cast hm_pos
      push_cast at h1 ⊢; linarith
    calc ((i + N + 1 : ℕ) : ℝ) ^ 3 ≤ (2 * ((i + N : ℕ) : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (by positivity) this 3
      _ = 8 * ((i + N : ℕ) : ℝ) ^ 3 := by ring
  have hexp := exp_neg_delta0_bound (i + N) K hm_pos
  have hpow_le : qrt (i + N) ^ (12 * k + 20) ≤ qrt (i + N) ^ (3 * K) := by
    refine pow_le_pow_right₀ hq_ge1 ?_; dsimp [K]; omega
  calc ((i + N : ℕ) : ℝ) ^ (3 * k) * |cSeq (i + N)|
      ≤ ((i + N : ℕ) : ℝ) ^ (3 * k) *
          (3 * (8 * ((i + N : ℕ) : ℝ) ^ 3) *
            ((K.factorial : ℝ) / (delta0 ^ K * qrt (i + N) ^ (3 * K)))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact le_trans hc (mul_le_mul (by linarith) hexp (Real.exp_pos _).le (by positivity))
    _ = C * (qrt (i + N) ^ (12 * k + 12) / qrt (i + N) ^ (3 * K)) := by
        dsimp [C]
        rw [← qrt_pow_four (i + N)]
        have hdk : 0 < delta0 ^ K := pow_pos delta0_pos K
        field_simp [hdk.ne', hq_pos.ne']
        ring
    _ ≤ C * (qrt (i + N) ^ (12 * k + 12) / qrt (i + N) ^ (12 * k + 20)) := by
        have hC_nn : 0 ≤ C := div_nonneg (by positivity) (pow_pos delta0_pos K).le
        refine mul_le_mul_of_nonneg_left ?_ hC_nn
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
    _ = C * (((i + N : ℕ) : ℝ) ^ 2)⁻¹ := by
        rw [← qrt_pow_four (i + N)]
        field_simp [hq_pos.ne']
        ring

lemma summable_cSeq : Summable (fun i : ℕ => |cSeq (i + N)|) := by
  simpa using summable_pow_mul_abs_cSeq 0

noncomputable def f (t : ℝ) : ℝ :=
  g t + ∑' i : ℕ, cSeq (i + N) * b (i + N) t

lemma f_contDiff : ContDiff ℝ (⊤ : ℕ∞) f := by
  unfold f
  refine g_contDiff.add ?_
  choose M hM_nn hM_bd using exists_omega_deriv_bound
  refine contDiff_tsum (v := fun k i => ((i + N : ℕ) : ℝ) ^ (3 * k) * |cSeq (i + N)| * M k)
    (fun i => contDiff_const.mul (b_contDiff (i + N)))
    (fun k _ => (summable_pow_mul_abs_cSeq k).mul_right (M k))
    (fun k i x _ => ?_)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_const_mul_field,
    norm_mul, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hbd := norm_iteratedFDeriv_b_le (i + N) k (M k) (hM_bd k) x
  calc |cSeq (i + N)| * ‖iteratedFDeriv ℝ k (b (i + N)) x‖
      ≤ |cSeq (i + N)| * (((i + N : ℕ) : ℝ) ^ (3 * k) * M k) :=
        mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
    _ = ((i + N : ℕ) : ℝ) ^ (3 * k) * |cSeq (i + N)| * M k := by ring

lemma L_f_eq_zero {m : ℕ} (hm : 0 < m) : L m f = 0 := by
  have hsum_pt : ∀ t : ℝ, Summable (fun i : ℕ => cSeq (i + N) * b (i + N) t) := by
    intro t
    refine Summable.of_norm_bounded summable_cSeq fun i => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (b_nonneg _ _)]
    calc |cSeq (i + N)| * b (i + N) t
        ≤ |cSeq (i + N)| * 1 := mul_le_mul_of_nonneg_left (b_le_one _ _) (abs_nonneg _)
      _ = |cSeq (i + N)| := mul_one _
  have hsum_L : Summable (fun i : ℕ => cSeq (i + N) * L m (b (i + N))) := by
    refine Summable.of_norm_bounded summable_cSeq fun i => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have hL_le : |L m (b (i + N))| ≤ 1 := by
      unfold L
      calc |∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * lam m j * b (i + N) ((j : ℝ) / m)|
          ≤ ∑ j ∈ Finset.range (m + 1),
              |(-1 : ℝ) ^ j * lam m j * b (i + N) ((j : ℝ) / m)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range (m + 1), lam m j := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_nonneg (lam_nonneg m j), abs_of_nonneg (b_nonneg _ _)]
            calc lam m j * b (i + N) ((j : ℝ) / m)
                ≤ lam m j * 1 := mul_le_mul_of_nonneg_left (b_le_one _ _) (lam_nonneg m j)
              _ = lam m j := mul_one _
        _ = (2 : ℝ)⁻¹ ^ m * ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) := by
            unfold lam; rw [← Finset.mul_sum]
        _ = 1 := by
            have : ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) = (2 : ℝ) ^ m := by
              exact_mod_cast Nat.sum_range_choose m
            rw [this, ← mul_pow]; norm_num
    calc |cSeq (i + N)| * |L m (b (i + N))|
        ≤ |cSeq (i + N)| * 1 := mul_le_mul_of_nonneg_left hL_le (abs_nonneg _)
      _ = |cSeq (i + N)| := mul_one _
  have hLf : L m f = L m g + ∑' i : ℕ, cSeq (i + N) * L m (b (i + N)) := by
    unfold L f
    have hsplit :
        ∑ j ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ j * lam m j * (g ((j : ℝ) / m) +
              ∑' i : ℕ, cSeq (i + N) * b (i + N) ((j : ℝ) / m)) =
        ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * lam m j * g ((j : ℝ) / m) +
        ∑ j ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ j * lam m j * ∑' i : ℕ, cSeq (i + N) * b (i + N) ((j : ℝ) / m) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]
    congr 1
    have h1 : ∀ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ j * lam m j * ∑' i : ℕ, cSeq (i + N) * b (i + N) ((j : ℝ) / m) =
        ∑' i : ℕ, cSeq (i + N) * ((-1 : ℝ) ^ j * lam m j * b (i + N) ((j : ℝ) / m)) := by
      intro j _
      rw [← tsum_mul_left]
      congr 1; funext i; ring
    rw [Finset.sum_congr rfl h1]
    have hsj : ∀ j ∈ Finset.range (m + 1),
        Summable (fun i : ℕ =>
          cSeq (i + N) * ((-1 : ℝ) ^ j * lam m j * b (i + N) ((j : ℝ) / m))) := by
      intro j _
      have := (hsum_pt ((j : ℝ) / m)).mul_left ((-1 : ℝ) ^ j * lam m j)
      exact this.congr fun i => by ring
    rw [← Summable.tsum_finsetSum hsj]
    congr 1; funext i
    rw [← Finset.mul_sum]
  rw [hLf]
  by_cases hmN : m < N
  · rw [L_g_eq_zero hm hmN, zero_add]
    have hz : ∀ i : ℕ, cSeq (i + N) * L m (b (i + N)) = 0 := fun i => by
      have hiN : N1 ≤ i + N := le_trans N1_le_N (Nat.le_add_left N i)
      rw [L_b_eq_zero hiN hm (by omega) (by omega), mul_zero]
    simp [hz]
  push Not at hmN
  rw [← hsum_L.sum_add_tsum_nat_add (m - N + 1)]
  have htail : ∑' i : ℕ, cSeq (i + (m - N + 1) + N) * L m (b (i + (m - N + 1) + N)) = 0 := by
    have hz : ∀ i : ℕ, cSeq (i + (m - N + 1) + N) * L m (b (i + (m - N + 1) + N)) = 0 := fun i => by
      have hiN : N1 ≤ i + (m - N + 1) + N := le_trans N1_le_N (by omega)
      rw [L_b_eq_zero hiN hm (by omega) (by omega), mul_zero]
    simp [hz]
  rw [htail, add_zero, Finset.sum_range_succ]
  have hhead : ∑ i ∈ Finset.range (m - N), cSeq (i + N) * L m (b (i + N)) =
      ∑ n ∈ Finset.Ico N m, cSeq n * L m (b n) := by
    refine Finset.sum_bij (fun i _ => i + N) ?_ ?_ ?_ ?_
    · intro i hi
      have := Finset.mem_range.mp hi
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro i1 _ i2 _ heq; omega
    · intro n hn
      obtain ⟨hNn, hnm⟩ := Finset.mem_Ico.mp hn
      exact ⟨n - N, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  rw [hhead, show m - N + N = m by omega, cSeq_eq hmN]
  have hne := L_b_self_ne_zero hmN
  field_simp [hne]
  ring

lemma f_zero : f 0 = 0 := by
  unfold f
  have hg0 : g 0 = 0 := by
    by_contra hne; linarith [(g_support_bounds hne).1]
  rw [hg0, zero_add]
  have hzt : ∀ i : ℕ, cSeq (i + N) * b (i + N) 0 = 0 := fun i => by
    have hiN : N1 ≤ i + N := le_trans N1_le_N (Nat.le_add_left N i)
    have hb0 : b (i + N) 0 = 0 := by
      by_contra hne
      have hlt := b_support_lt hiN hne
      have hx := (xSeq_in_range hiN).1
      have hq := qrt_ge_of_N1_le hiN
      have hinv := inv_cube_le_frac_qrt hiN
      have hq_inv : (qrt (i + N))⁻¹ ≤ 1 / 10000 := by
        rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
      have := (abs_lt.mp hlt).1
      linarith
    rw [hb0, mul_zero]
  simp [hzt]

lemma f_t0 : f t0 = 1 := by
  unfold f
  rw [g_t0]
  have hz : ∑' i : ℕ, cSeq (i + N) * b (i + N) t0 = 0 := by
    have hzt : ∀ i : ℕ, cSeq (i + N) * b (i + N) t0 = 0 := fun i => by
      have hiN : N1 ≤ i + N := le_trans N1_le_N (Nat.le_add_left N i)
      have hbt : b (i + N) t0 = 0 := by
        by_contra hne
        have hlt := b_support_lt hiN hne
        have hx := (xSeq_in_range hiN).1
        have hq := qrt_ge_of_N1_le hiN
        have hinv := inv_cube_le_frac_qrt hiN
        have hq_inv : (qrt (i + N))⁻¹ ≤ 1 / 10000 := by
          rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
        have := (abs_lt.mp hlt).1
        linarith [t0_bounds.2]
      rw [hbt, mul_zero]
    simp [hzt]
  rw [hz, add_zero]

end OMA.P_mo_131975_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_131975_c2.main) := by
  intro hmain
  obtain ⟨p, hdeg, hp⟩ :=
    hmain 0 OMA.P_mo_131975_c2.f OMA.P_mo_131975_c2.f_contDiff.contDiffOn
      (fun m hm => by
        simpa only [zero_add] using
          OMA.P_mo_131975_c2.dividedDifference_eq_zero_of_L_eq_zero
            OMA.P_mo_131975_c2.f m hm (OMA.P_mo_131975_c2.L_f_eq_zero hm))
  have hdeg0 : p.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
  have hC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  have h0 := hp 0 ⟨le_rfl, by norm_num⟩
  have ht := hp OMA.P_mo_131975_c2.t0
    ⟨by linarith [OMA.P_mo_131975_c2.t0_bounds.1],
     by linarith [OMA.P_mo_131975_c2.t0_bounds.2]⟩
  rw [hC, Polynomial.eval_C, OMA.P_mo_131975_c2.f_zero] at h0
  rw [hC, Polynomial.eval_C, OMA.P_mo_131975_c2.f_t0] at ht
  linarith
