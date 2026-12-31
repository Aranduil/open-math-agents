import OMAStatements.S_oeis_a122380
import Mathlib

open OMA.S_oeis_a122380 Filter Topology Nat

theorem F (q : ℕ) (h : 692 ≤ q) : 256 ^ q ≤ q ! := by
  induction q, h using Nat.le_induction with
  | base => decide +kernel
  | succ q hq ih =>
    rw [pow_succ, factorial_succ, mul_comm (q + 1)]; exact Nat.mul_le_mul ih (by omega)

theorem B (N : ℕ) : (Finset.Icc 1 N).filter (fun k => ¬ k ^ 2 < (P k)!) ⊆
    smoothNumbersUpTo N (max 692 (log 2 N / 4) + 1) := by
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_Icc, not_lt] at hk
  rw [mem_smoothNumbersUpTo, mem_smoothNumbers]
  refine ⟨hk.1.2, by omega, fun p hp => ?_⟩
  have h1 : p ≤ P k := Finset.le_sup (f := id) (mem_primeFactors_iff_mem_primeFactorsList.2 hp)
  suffices P k ≤ max 692 (log 2 N / 4) by omega
  by_contra! h
  have h2 : N < 2 ^ (4 * P k) :=
    (lt_pow_succ_log_self (by norm_num) N).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  refine absurd hk.2 (not_le.2 ?_)
  calc k ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hk.1.2 2
    _ < (2 ^ (4 * P k)) ^ 2 := Nat.pow_lt_pow_left h2 (by norm_num)
    _ = 256 ^ P k := by rw [← pow_mul, show 4 * P k * 2 = 8 * P k by ring, pow_mul]; norm_num
    _ ≤ _ := F _ (by omega)

theorem C (N : ℕ) (hN : 0 < N) : (((Finset.Icc 1 N).filter (fun k => ¬ k ^ 2 < (P k)!)).card : ℝ) ≤
    2 ^ 693 * √√(N : ℝ) ^ 3 := by
  have h := (Finset.card_le_card (B N)).trans (smoothNumbersUpTo_card_le _ _)
  have hp : (max 692 (log 2 N / 4) + 1).primesBelow.card ≤ 692 + log 2 N / 4 + 1 :=
    (Finset.card_filter_le _ _).trans (by simp)
  have h3 : ((2 : ℝ) ^ (log 2 N / 4)) ≤ √√(N : ℝ) := by
    rw [Real.le_sqrt (by positivity), Real.le_sqrt (by positivity), ← pow_mul, ← pow_mul]
    exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (pow_log_le_self 2 hN.ne')
    all_goals positivity
  have h4 : ((sqrt N : ℕ) : ℝ) ≤ √√(N : ℝ) ^ 2 := by
    rw [Real.sq_sqrt (Real.sqrt_nonneg _)]; exact Real.nat_sqrt_le_real_sqrt
  calc _ ≤ ((2 ^ (692 + log 2 N / 4 + 1) * sqrt N : ℕ) : ℝ) := by
        exact_mod_cast h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hp))
    _ = 2 ^ 693 * (2 ^ (log 2 N / 4) * (sqrt N : ℝ)) := by push_cast; ring
    _ ≤ 2 ^ 693 * (√√(N : ℝ) * √√(N : ℝ) ^ 2) := by gcongr
    _ = _ := by ring

theorem OMA.solution : type_of% @OMA.S_oeis_a122380.main := by
  have hb : Tendsto (fun N : ℕ => (2 : ℝ) ^ 693 / √√(N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop).comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub hb)
    tendsto_const_nhds ?_ ?_
  all_goals filter_upwards [eventually_gt_atTop 0] with N hN
  · have e := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 N)
      (fun k => k ^ 2 < (P k)!)
    simp only [card_Icc, add_tsub_cancel_right] at e
    have hc := C N hN
    set t := √√(N : ℝ)
    have ht : 0 < t := by positivity
    have hN : (N : ℝ) = t ^ 4 := by
      rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
    rw [le_div_iff₀ (by positivity), sub_mul, hN, show (2 : ℝ) ^ 693 / t * t ^ 4 = 2 ^ 693 * t ^ 3 by
      field_simp]
    have : ((Finset.filter (fun k => k ^ 2 < (P k)!) (Finset.Icc 1 N)).card : ℝ) =
        N - ((Finset.filter (fun k => ¬ k ^ 2 < (P k)!) (Finset.Icc 1 N)).card : ℝ) :=
      by rw [eq_sub_iff_add_eq]; exact_mod_cast e
    rw [this, hN]
    linarith
  · rw [div_le_one (by positivity)]
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
