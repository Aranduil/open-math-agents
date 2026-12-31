import OMAReductions.R_oeis_a309121_R1_H2_R1_H2_R2

-- Step oeis-a309121.R1.H2.R1.H2.R2.H1: hypothesis H1 of reduction oeis-a309121.R1.H2.R1.H2.R2
-- Credit: @BeckettKaplinski
-- H1 := ∀ L U : ℕ, 2 ≤ L → L ≤ U → (U-L)^2 < 4*L →     (∑ m ∈ Icc L U with ¬ m.Prime, (ArithmeticFunction.vonMangoldt m)^2) ≤ 3/4 * (Real.log U)^2

open Finset ArithmeticFunction
open OMA.R_oeis_a309121_R1_H2_R1_H2_R2 (unique_power)

namespace ShortIntervalMoment

-- Centering the telescoping difference at k gives denominator k² - 1/4.
lemma reciprocal (N : ℕ) :
    (∑ k ∈ Icc 2 N, 1 / (k:ℝ)^2) ≤ 2/3 := by
  by_cases hn : N < 2
  · rw [Icc_eq_empty_of_lt hn, sum_empty]
    norm_num
  suffices ∀ n : ℕ, 2 ≤ n →
      (∑ k ∈ Icc 2 n, 1 / (k:ℝ)^2) + 2 / (2*(n:ℝ)+1) ≤ 2/3 by
    exact (le_add_of_nonneg_right (by positivity)).trans (this N (by omega))
  intro n h
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [sum_Icc_succ_top (by omega : 2 ≤ n+1), Nat.cast_add, Nat.cast_one, add_assoc]
    refine le_trans (add_le_add_right ?_ _) ih
    field_simp
    linarith

-- Prime-power decomposition and charging adapted from @kumagi.
-- Credit: @kumagi
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/09fac9909123502781e6184722c0d583d9520168/reductions/oeis-a309121.R1.H2.R1.H2.R2.lean#L49-L143
lemma charge {L U : ℕ} (hs : (U-L)^2 < 4*L)
    (F : ℕ → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (zero : ∀ m, ¬ IsPrimePow m → F m = 0)
    (cost : ∀ p k : ℕ, p.Prime → 2 ≤ k → p^k ≤ U → F (p^k) ≤ 1/(k:ℝ)^2 * C) :
    (∑ m ∈ Icc L U with ¬ m.Prime, F m) ≤ 2/3 * C := by
  let S := (Icc L U).filter (fun m => ¬ m.Prime ∧ IsPrimePow m)
  have hr : (∑ m ∈ Icc L U with ¬ m.Prime, F m) = ∑ m ∈ S, F m := by
    symm
    apply sum_subset (fun m hm => mem_filter.mpr
      ⟨(mem_filter.mp hm).1,(mem_filter.mp hm).2.1⟩)
    intro m hm hn
    have hh : ¬ IsPrimePow m := fun h => hn (mem_filter.mpr
      ⟨(mem_filter.mp hm).1,(mem_filter.mp hm).2,h⟩)
    exact zero m hh
  have decomp (m : S) : ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ (m:ℕ) = p^k := by
    obtain ⟨_,hn,hm⟩ := mem_filter.mp m.property
    obtain ⟨p,k,hp,hk,he⟩ := (isPrimePow_nat_iff _).mp hm
    refine ⟨p,k,hp,?_,he.symm⟩
    by_contra! hl
    have hk1 : k = 1 := by omega
    rw [hk1,pow_one] at he
    exact hn (he ▸ hp)
  choose p k hpk using decomp
  have hmem (m : S) : p m ^ k m ∈ Icc L U := by
    rw [← (hpk m).2.2]; exact (mem_filter.mp m.property).1
  have hi : Function.Injective k := by
    intro m n h
    have hm := hmem m
    rw [h] at hm
    have hp := unique_power hs (hpk n).2.1 (hpk m).1.one_le (hpk n).1.one_le hm (hmem n)
    exact Subtype.ext (by rw [(hpk m).2.2,(hpk n).2.2,h,hp])
  have hsub : S.attach.image k ⊆ Icc 2 U := by
    intro t ht
    obtain ⟨m,_,rfl⟩ := mem_image.mp ht
    exact mem_Icc.mpr ⟨(hpk m).2.1,
      (Nat.lt_pow_self (hpk m).1.one_lt (n := k m)).le.trans (mem_Icc.mp (hmem m)).2⟩
  rw [hr, ← sum_attach S]
  calc
    _ ≤ ∑ m ∈ S.attach, (1/(k m:ℝ)^2) * C := by
      apply sum_le_sum
      intro m _
      obtain ⟨hp,hk,he⟩ := hpk m
      rw [he]
      exact cost _ _ hp hk (mem_Icc.mp (hmem m)).2
    _ ≤ 2/3 * C := by
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ hc
      refine le_trans ?_ (reciprocal U)
      have he := sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => 1/(i:ℝ)^2) hsub
        (fun _ _ _ => by positivity)
      rwa [sum_image hi.injOn] at he

end ShortIntervalMoment

theorem OMA.solution : OMA.R_oeis_a309121_R1_H2_R1_H2_R2.H1 := by
  unfold OMA.R_oeis_a309121_R1_H2_R1_H2_R2.H1
  intro L U _ _ hs
  refine le_trans (b := 2/3 * (Real.log U)^2) ?_
    (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
  refine ShortIntervalMoment.charge hs (fun m => (ArithmeticFunction.vonMangoldt m)^2) _ (sq_nonneg _) ?_ ?_
  · intro m hm
    simp [vonMangoldt_eq_zero_iff.mpr hm]
  intro p k hp hk hu
  rw [vonMangoldt_apply_pow (by omega),vonMangoldt_apply_prime hp]
  have hl : (k:ℝ) * Real.log p ≤ Real.log U := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by exact_mod_cast hp.pos) _) (by exact_mod_cast hu)
  have hp0 := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp.one_le)
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity), ← mul_pow, mul_comm]
  exact pow_le_pow_left₀ (by positivity) hl _
