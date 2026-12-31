import OMAStatements.S_oeis_a345096
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/40ada5500a9cbf590b81774823a27a1d7a27669f/proofs/oeis-a345096.lean
open Finset Filter Topology OMA.S_oeis_a345096 in
theorem OMA.solution : type_of% @OMA.S_oeis_a345096.main := by
  have ib (k : ℕ) (hk : 2 ≤ k) (i : ℕ) (hi : 1 ≤ i) : i * k ≤ k ^ i := by
    induction i, hi using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      rw [pow_succ, Nat.add_mul, one_mul]
      refine le_trans ?_ (Nat.mul_le_mul_right k ih)
      nlinarith [Nat.mul_le_mul_left (i*k) hk]
  let pw n k := (Icc 1 k).filter λ i ↦ k ^ i ∣ n
  let tr n := ∑ k ∈ Icc 1 n, k
  have se n k i (hk : 0 < k) : summand n k i = 1 + if k ^ i ∣ n then k - 1 else 0 := by
    have hm' : (((k ^ i : ℕ) : ℚ)) ≠ 0 := by positivity
    unfold summand; dsimp
    by_cases hd : k ^ i ∣ n
    · obtain ⟨t, ht⟩ := hd
      rw [if_pos ⟨t, ht⟩, show (n : ℚ) / (k ^ i : ℕ) = t from (div_eq_iff hm').2 (by rw [mul_comm]; exact_mod_cast ht)]
      simp; omega
    · have hq : (n : ℚ) / (k ^ i : ℕ) ∉ Set.range (Int.cast : ℤ → ℚ) := λ ⟨z, hz⟩ ↦
        hd (Int.natCast_dvd_natCast.1 ⟨z, by rw [mul_comm]; exact_mod_cast (div_eq_iff hm').1 hz.symm⟩)
      rw [if_neg hd, (Int.ceil_eq_floor_add_one_iff_notMem _).2 hq]; simp
  have bds n (hn : 0 < n) : tr n ≤ value n ∧ value n ≤ tr n + 2 * (Nat.sqrt n + 1) * n := by
    have hs : value n = tr n + ∑ k ∈ Icc 1 n, (pw n k).card * (k - 1) := by
      unfold value tr; rw [← sum_add_distrib]
      exact sum_congr rfl λ k hk ↦ by simp_rw [se n k _ (mem_Icc.1 hk).1]; rw [sum_add_distrib, ← sum_filter]; simp [pw]
    have eb {k} (hk : 0 < k) : (pw n k).card * (k - 1) ≤ if k ∈ n.divisors then n else 0 := by
      by_cases hd : k ∈ n.divisors
      · rw [if_pos hd]; by_cases h1 : k = 1; · simp [h1]
        have hc := card_le_card (show pw n k ⊆ Icc 1 (n / k) from λ i hi ↦ by
          obtain ⟨hi', hdiv⟩ := mem_filter.1 hi; have h1' := (mem_Icc.1 hi').1
          exact mem_Icc.2 ⟨h1', (Nat.le_div_iff_mul_le hk).2 ((ib k (by omega) i h1').trans (Nat.le_of_dvd hn hdiv))⟩)
        simp only [Nat.card_Icc, Nat.add_sub_cancel] at hc
        exact (Nat.mul_le_mul hc (Nat.sub_le k 1)).trans (Nat.div_mul_le_self n k)
      · rw [if_neg hd, show pw n k = ∅ from eq_empty_iff_forall_notMem.2 λ i hi ↦ by
          obtain ⟨hi', hdiv⟩ := mem_filter.1 hi; have := (mem_Icc.1 hi').1
          exact hd (Nat.mem_divisors.2 ⟨(dvd_pow_self k (by omega)).trans hdiv, hn.ne'⟩)]; simp
    have db : n.divisors.card ≤ 2 * (Nat.sqrt n + 1) := by
      let sm := range (Nat.sqrt n + 1)
      have cov : n.divisors ⊆ sm ∪ sm.image (n / ·) := λ d hd ↦ by
        have hp := Nat.div_mul_cancel (Nat.mem_divisors.1 hd).1
        simp only [sm,mem_union,mem_range,mem_image]
        by_cases hsm : d ≤ Nat.sqrt n
        · exact .inl (by omega)
        have hq := Nat.div_pos (Nat.le_of_dvd hn (Nat.mem_divisors.1 hd).1) (Nat.pos_of_mem_divisors hd)
        refine .inr ⟨n / d, ?_, (congrArg (· / (n / d)) hp.symm).trans (Nat.mul_div_cancel_left d hq)⟩
        by_contra! hl
        exact (Nat.lt_succ_sqrt n).not_ge ((Nat.mul_le_mul hl (show n.sqrt+1 ≤ d by omega)).trans_eq hp)
      have := (card_le_card cov).trans (card_union_le _ _); have := card_image_le (s := sm) (f := (n / ·)); have : sm.card = Nat.sqrt n + 1 := card_range _; omega
    rw [hs]; refine ⟨by omega, Nat.add_le_add_left ?_ _⟩
    calc _ ≤ ∑ k ∈ Icc 1 n, (if k ∈ n.divisors then n else 0) := sum_le_sum λ k hk ↦ eb (mem_Icc.1 hk).1
      _ = ((Icc 1 n).filter (· ∈ n.divisors)).card * n := by rw [← sum_filter]; simp
      _ ≤ n.divisors.card * n := Nat.mul_le_mul_right n (card_le_card λ _ hi ↦ (mem_filter.1 hi).2)
      _ ≤ _ := Nat.mul_le_mul_right n db
  have tt n : 2 * tr n = n * (n + 1) := by
    induction n with
    | zero => simp [tr]
    | succ n ih =>
      unfold tr at *; rw [sum_Icc_succ_top (by omega)]; nlinarith
  have tl : Tendsto (λ n : ℕ => (tr n : ℝ) / n ^ 2) atTop (𝓝 (1 / 2)) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))).div_const 2
    rw [add_zero] at h
    refine h.congr' ?_; filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    have : 2 * (tr n : ℝ) = n * (n + 1) := by exact_mod_cast tt n
    field_simp; linarith
  have sr : Tendsto (λ n : ℕ => (Real.sqrt n + 1) / n) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).add
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    rw [zero_add] at h
    refine h.congr' ?_; filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : 0 < (n : ℝ) := by positivity
    dsimp
    field_simp [(Real.sqrt_pos.2 hp).ne']; nlinarith [Real.sq_sqrt hp.le]
  have hu := tl.add (sr.const_mul 2); rw [mul_zero, add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tl hu ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_le_div_of_nonneg_right (by exact_mod_cast (bds n hn).1) (sq_nonneg _)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : 0 < (n : ℝ) := by positivity
    have hs := Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' n : ((Nat.sqrt n : ℝ) ^ 2 ≤ n))
    have : (value n : ℝ) ≤ tr n + 2 * ((Nat.sqrt n : ℝ) + 1) * n := by exact_mod_cast (bds n hn).2
    field_simp; nlinarith [mul_le_mul_of_nonneg_right hs hp.le]
