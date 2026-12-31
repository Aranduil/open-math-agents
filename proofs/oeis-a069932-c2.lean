import OMAStatements.S_oeis_a069932_c2
import Mathlib

/-
The lemmas from weight to reciprocal_limit, and the squeeze in the lemma limit, are the
argument of the merged proof of the earlier edition (@Aryan-Poonacha, upstream PR 34667),
reused here in shortened form: double count the multiples of each totient, and expand
k/phi(k) over finite sets of primes. The lemmas bridge, landau_gt and the last theorem are
new: they identify the constant with the series over squarefree numbers and bound it below.
-/

namespace OMA.P069932c2
open Finset Filter Topology OMA.S_oeis_a069932_c2

noncomputable def weight (p : ℕ) : ℝ := if p.Prime then 1 / (p-1 : ℕ) else 0
noncomputable def w (s : Finset ℕ) : ℝ := ∏ p ∈ s, weight p
def den (s : Finset ℕ) : ℕ := ∏ p ∈ s, p
noncomputable def coeff (s : Finset ℕ) : ℝ := w s / den s

lemma coeff_eq (s : Finset ℕ) : coeff s = ∏ p ∈ s, weight p / p := by
  simp [coeff, w, den, prod_div_distrib]
lemma weight_nn (p : ℕ) : 0 ≤ weight p := by unfold weight; split <;> positivity
lemma w_nn (s : Finset ℕ) : 0 ≤ w s := prod_nonneg fun p _ ↦ weight_nn p
lemma coeff_nn (s : Finset ℕ) : 0 ≤ coeff s := div_nonneg (w_nn s) (Nat.cast_nonneg _)

lemma coeff_sum : Summable coeff := by
  have hn (p : ℕ) : 0 ≤ weight p / p := div_nonneg (weight_nn p) p.cast_nonneg
  have h : Summable fun p : ℕ ↦ weight p / p := by
    refine .of_nonneg_of_le hn (fun p ↦ ?_) ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left 2)
    unfold weight
    split
    next hp =>
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      rw [Nat.cast_pred hp.pos, div_div, mul_one_div, div_le_div_iff₀ (by nlinarith) (by positivity)]
      nlinarith
    next => simp
  exact (summable_finsetProd_of_summable_nonneg hn h).congr fun s ↦ (coeff_eq s).symm

lemma expand_all {k : ℕ} (hk : 0 < k) :
    HasSum (fun s ↦ if den s ∣ k then w s else 0) ((k:ℝ)/k.totient) := by
  have h := congrArg ((↑) : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors k)
  push_cast at h
  have e : (k:ℝ)/k.totient = ∑ s ∈ k.primeFactors.powerset, w s := by
    unfold w
    rw [← prod_one_add, h, div_mul_cancel_left₀ (by positivity), ← prod_inv_distrib]
    refine prod_congr rfl fun p hp ↦ ?_
    have hp := Nat.prime_of_mem_primeFactors hp
    have : (p:ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
    have : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [weight, if_pos hp, Nat.cast_pred hp.pos]
    field_simp
    ring
  have hd : ∀ s ∈ k.primeFactors.powerset, den s ∣ k := fun s hs ↦
    (prod_dvd_prod_of_subset s _ id (mem_powerset.mp hs)).trans k.prod_primeFactors_dvd
  rw [e, ← sum_ite_of_true hd w fun _ ↦ 0]
  exact hasSum_sum_of_ne_finset_zero fun s hs ↦ ite_eq_right_iff.mpr fun hd ↦ of_not_not fun h ↦
    hs <| mem_powerset.mpr fun p hp ↦ Nat.mem_primeFactors.mpr
      ⟨of_not_not fun hn ↦ h (prod_eq_zero hp (if_neg hn)), (dvd_prod_of_mem id hp).trans hd, hk.ne'⟩

lemma hlog : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma hb (n d : ℕ) : (harmonic (n/d) : ℝ) ≤ 1 + Real.log n :=
  le_trans (Rat.cast_le.mpr <| sum_le_sum_of_subset_of_nonneg (range_mono <| n.div_le_self d)
    fun _ _ _ ↦ by positivity) (harmonic_le_one_add_log n)

lemma hratio (d : ℕ) (hd : 0 < d) :
    Tendsto (fun n : ℕ ↦ (harmonic (n / d) : ℝ) / Real.log n) atTop (𝓝 1) := by
  refine tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' ?_ (hlog.const_div_atTop (1 + Real.log d)))
  filter_upwards [hlog.eventually_gt_atTop 0, eventually_ge_atTop d] with n hN hn
  have h1 := log_add_one_le_harmonic (n/d)
  have h3 : Real.log n ≤ Real.log (↑(n/d+1)) + Real.log d := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by norm_cast; omega)
      (by exact_mod_cast ((Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)).le)
  rw [div_sub_one hN.ne', norm_div, Real.norm_of_nonneg hN.le]
  gcongr
  exact abs_le.mpr ⟨by linarith, by linarith [hb n d, Real.log_natCast_nonneg d]⟩

lemma multiples (c : ℝ) (n d : ℕ) :
    (∑ k ∈ Icc 1 n, (if d ∣ k then c else 0) * (k:ℝ)⁻¹) = c / d * harmonic (n/d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih, Nat.succ_div]
    split_ifs with h
    · have : (((n/d+1)*d : ℕ) : ℝ) = (n+1 : ℕ) := by
        rw [← Nat.succ_div_of_dvd h, Nat.div_mul_cancel h]
      push_cast at this
      rw [harmonic_succ]
      push_cast
      rw [← this, mul_inv]
      ring
    · simp

lemma swap_sum (n : ℕ) (f : ℕ → ℝ) :
    HasSum (fun s ↦ ∑ k ∈ Icc 1 n, (if den s ∣ k then w s else 0) * f k)
      (∑ k ∈ Icc 1 n, (k:ℝ)/k.totient * f k) :=
  hasSum_sum fun _ hk ↦ (expand_all (mem_Icc.mp hk).1).mul_right _

lemma recip_expand (n : ℕ) :
    (∑ k ∈ Icc 1 n, (k.totient:ℝ)⁻¹) = ∑' s, coeff s * (harmonic (n/den s):ℝ) := by
  refine (sum_congr rfl fun k hk ↦ ?_).trans ((swap_sum n fun k ↦ (k:ℝ)⁻¹).tsum_eq.symm.trans
    (tsum_congr fun s ↦ multiples (w s) n (den s)))
  have : (k:ℝ) ≠ 0 := by simp at hk ⊢; omega
  field_simp

lemma raw_bound (n : ℕ) : (∑ k ∈ Icc 1 n, (k:ℝ)/k.totient) ≤ n * ∑' s, coeff s := by
  have h := swap_sum n fun _ ↦ 1
  simp only [mul_one, ← sum_filter, sum_const, nsmul_eq_mul] at h
  refine hasSum_le (fun s ↦ ?_) h (coeff_sum.hasSum.mul_left _)
  rw [show ((Icc 1 n).filter (den s ∣ ·)).card = n / den s from
    Nat.Ioc_filter_dvd_card_eq_div n (den s)]
  exact (mul_le_mul_of_nonneg_right Nat.cast_div_le (w_nn s)).trans_eq (by rw [coeff]; ring)

lemma count_real (n : ℕ) : ∑ t ∈ Icc 1 n, (a t : ℝ) =
    ∑ k ∈ Icc 1 n, (((n/k.totient : ℕ):ℝ) - ((k-1)/k.totient : ℕ)) := by
  have h : ∑ t ∈ Icc 1 n, a t =
      ∑ k ∈ Icc 1 n, ∑ t ∈ Ioc (k-1) n, if k.totient ∣ t then 1 else 0 := by
    simp_rw [a, card_filter]
    exact sum_comm' fun t k ↦ by simp; omega
  rw [← Nat.cast_sum, h, Nat.cast_sum]
  refine sum_congr rfl fun k hk ↦ eq_sub_of_add_eq ?_
  have := sum_Ioc_consecutive (fun t ↦ if k.totient ∣ t then 1 else 0) (k-1).zero_le
    (show k-1 ≤ n by simp at hk; omega)
  simp only [← card_filter, Nat.Ioc_filter_dvd_card_eq_div] at this ⊢
  rw [add_comm] at this
  exact_mod_cast this

lemma count_lower (n : ℕ) :
    (n:ℝ)*(∑ k ∈ Icc 1 n, (k.totient:ℝ)⁻¹) - n - (∑ k ∈ Icc 1 n,(k:ℝ)/k.totient)
      ≤ ∑ t ∈ Icc 1 n, (a t:ℝ) := by
  have e : (n:ℝ) = ∑ k ∈ Icc 1 n, 1 := by simp
  rw [count_real, mul_sum]
  nth_rw 2 [e]
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun k _ ↦ ?_
  have h1 := (Nat.sub_one_lt_floor ((n:ℝ)/k.totient)).le
  rw [Nat.floor_div_eq_div] at h1
  have h2 : (((k-1)/k.totient : ℕ):ℝ) ≤ k/k.totient := Nat.cast_div_le.trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (k.sub_le 1)) (Nat.cast_nonneg _))
  rw [← div_eq_mul_inv]
  linarith

lemma reciprocal_limit : Tendsto (fun n : ℕ ↦ (∑ k ∈ Icc 1 n, (k.totient:ℝ)⁻¹)/Real.log n)
    atTop (𝓝 (∑' s, coeff s)) := by
  simp_rw [recip_expand, ← tsum_div_const, mul_div_assoc]
  refine tendsto_tsum_of_dominated_convergence (coeff_sum.mul_left 2) (fun s ↦ ?_) ?_
  · obtain hd | hd := (den s).eq_zero_or_pos
    · simp [coeff, hd]
    · simpa using (hratio _ hd).const_mul (coeff s)
  · filter_upwards [hlog.eventually_ge_atTop 1] with n hn s
    have h : 0 ≤ (harmonic (n/den s):ℝ) :=
      Rat.cast_nonneg.mpr (sum_nonneg fun _ _ ↦ by positivity)
    rw [Real.norm_of_nonneg (mul_nonneg (coeff_nn s) (div_nonneg h (by linarith))), mul_comm 2]
    exact mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (by linarith)).mpr (by linarith [hb n (den s)])) (coeff_nn s)

lemma limit : Tendsto (fun n : ℕ => (∑ k ∈ Icc 1 n, (a k : ℝ)) / (n * Real.log n))
    atTop (𝓝 (∑' s, coeff s)) := by
  have h := reciprocal_limit.sub (hlog.const_div_atTop (1 + ∑' s, coeff s))
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h reciprocal_limit ?_ ?_
  all_goals
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n:ℝ) ≠ 0 := by positivity
  · rw [← sub_div, ← mul_div_mul_left _ (Real.log n) hn']
    gcongr
    linarith [count_lower n, raw_bound n]
  · rw [← mul_div_mul_left _ (Real.log n) hn', count_real, mul_sum]
    gcongr
    exact (sub_le_self _ (Nat.cast_nonneg _)).trans Nat.cast_div_le

/-- The constant as a series over squarefree numbers. -/
lemma bridge : HasSum term (∑' s, coeff s) := by
  refine (hasSum_subtype_iff_of_support_subset (s := {d | Squarefree d}) fun d h ↦
    of_not_not fun hd ↦ h (if_neg hd)).mp ?_
  refine ((Function.Injective.hasSum_iff (g := fun d : {d : ℕ | Squarefree d} ↦ d.1.primeFactors)
    (fun x y h ↦ Subtype.ext ?_) fun s hs ↦ ?_).mpr coeff_sum.hasSum).congr_fun
    fun ⟨d, (hd : Squarefree d)⟩ ↦ ?_
  · rw [← Nat.prod_primeFactors_of_squarefree x.2, ← Nat.prod_primeFactors_of_squarefree y.2]
    exact congrArg (∏ p ∈ ·, p) h
  · refine div_eq_zero_iff.mpr (.inl (of_not_not fun h ↦ ?_))
    have : ∀ p ∈ s, p.Prime := fun p hp ↦ of_not_not fun hn ↦ h (prod_eq_zero hp (if_neg hn))
    exact hs ⟨⟨den s, squarefree_prod_of_pairwise_isCoprime
      (fun p hp q hq hpq ↦ Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (this p hp) (this q hq)).mpr hpq))
      fun p hp ↦ (this p hp).prime.squarefree⟩, Nat.primeFactors_prod this⟩
  · have h := Nat.totient_mul_prod_primeFactors d
    rw [Nat.prod_primeFactors_of_squarefree hd, mul_comm d] at h
    have e : w d.primeFactors = (d.totient:ℝ)⁻¹ := by
      rw [Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hd.ne_zero) h, Nat.cast_prod,
        ← prod_inv_distrib]
      exact prod_congr rfl fun p hp ↦ by
        rw [weight, if_pos (Nat.prime_of_mem_primeFactors hp), one_div]
    change term d = w d.primeFactors / den d.primeFactors
    rw [term, if_pos hd, e, den, Nat.prod_primeFactors_of_squarefree hd]
    ring

lemma landau_gt : (19 / 10 : ℝ) < ∑' s, coeff s := by
  refine lt_of_lt_of_le ?_ (coeff_sum.sum_le_tsum (powerset {2,3,5,7,11,13,17}) fun s _ ↦ coeff_nn s)
  simp_rw [coeff_eq, ← prod_one_add]
  norm_num [weight]

end OMA.P069932c2

open OMA.S_oeis_a069932_c2 OMA.P069932c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a069932_c2.main := by
  have hl : landau = ∑' s, coeff s := bridge.tsum_eq
  exact ⟨bridge.summable, hl ▸ landau_gt, hl ▸ limit⟩
