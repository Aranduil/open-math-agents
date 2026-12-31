import OMAStatements.S_oeis_a210377_c2

open OMA.S_oeis_a210377_c2
open Finset PowerSeries

namespace OMA.P_oeis_a210377_c2

abbrev Cell := Fin 2 × Fin 2

def tuples (m : ℕ) : Finset (Cell → ℕ) := piAntidiag univ m

@[simp] lemma mem_tuples {m : ℕ} {f : Cell → ℕ} :
    f ∈ tuples m ↔ ∑ i, f i = m := by simp [tuples]

lemma card_tuples (m : ℕ) : (tuples m).card = (m + 3).choose 3 := by
  unfold tuples
  rw [← map_sym_eq_piAntidiag, card_map, sym_univ, card_univ, Sym.card_sym_eq_choose]
  rw [show Fintype.card Cell = 4 by decide]
  rw [show 4 + m - 1 = m + 3 by omega, Nat.choose_symm_add]

def bad (n : ℕ) (i : Cell) : Finset (Cell → ℕ) :=
  (tuples (n + 5)).filter fun f => n < f i

lemma card_bad (n : ℕ) (i : Cell) : (bad n i).card = 35 := by
  classical
  let d : Cell → ℕ := Pi.single i (n + 1)
  have hd : ∑ j, d j = n + 1 := by simp [d]
  have hdi : d i = n + 1 := by simp [d]
  have he : (tuples 4).card = (bad n i).card := by
    refine card_bij (fun f _ => f + d) ?_ (fun _ _ _ _ h => add_right_cancel h) ?_
    · intro f hf
      simp only [bad, mem_filter, mem_tuples, Pi.add_apply] at hf ⊢
      rw [sum_add_distrib, hf, hd, hdi]
      omega
    · intro f hf
      simp only [bad, mem_filter, mem_tuples] at hf
      have h : f - d + d = f := by
        funext j
        change f j - d j + d j = f j
        apply Nat.sub_add_cancel
        by_cases hj : j = i
        · subst j
          omega
        · simp [d, Pi.single_eq_of_ne hj]
      refine ⟨f - d, mem_tuples.mpr ?_, h⟩
      have hs := congrArg (fun g : Cell → ℕ => ∑ j, g j) h
      simp only [Pi.add_apply, sum_add_distrib, hd, hf.1] at hs
      omega
  rw [← he, card_tuples]
  decide

lemma count (n : ℕ) (hn : 3 < n) : a n + 140 = (n + 8).choose 3 := by
  classical
  let b := (univ : Finset Cell).biUnion (bad n)
  have hb : b ⊆ tuples (n + 5) := by
    intro f hf
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hf
    exact (mem_filter.mp hi).1
  have hd : (↑(univ : Finset Cell) : Set Cell).PairwiseDisjoint (bad n) := by
    intro i _ j _ hij
    change Disjoint (bad n i) (bad n j)
    rw [disjoint_left]
    intro f hi hj
    simp only [bad, mem_filter, mem_tuples] at hi hj
    have hsum := Finset.add_le_sum (s := (univ : Finset Cell)) (f := f)
      (fun k _ => Nat.zero_le (f k)) (mem_univ i) (mem_univ j) hij
    omega
  have hbc : b.card = 140 := by
    change ((univ : Finset Cell).biUnion (bad n)).card = 140
    rw [card_biUnion hd]
    simp [card_bad, Cell]
  have mem_good (f : Cell → ℕ) :
      f ∈ tuples (n + 5) \ b ↔ (∑ i, f i = n + 5) ∧ ∀ i, f i ≤ n := by
    simp only [mem_sdiff, mem_tuples, b, mem_biUnion, mem_univ, true_and,
      bad, mem_filter, not_exists]
    constructor
    · rintro ⟨hs, h⟩
      exact ⟨hs, fun i => le_of_not_gt (fun hi => h i ⟨hs, hi⟩)⟩
    · rintro ⟨hs, h⟩
      exact ⟨hs, fun i hi => (not_lt_of_ge (h i)) hi.2⟩
  have hg : a n = (tuples (n + 5) \ b).card := by
    unfold a
    refine card_bij (fun M _ i => (M i.1 i.2 : ℕ)) ?_ ?_ ?_
    · intro M hM
      refine (mem_good _).mpr ⟨?_, fun i => Nat.le_of_lt_succ (M i.1 i.2).isLt⟩
      simpa only [Fintype.sum_prod_type, mem_filter, mem_univ, true_and] using hM
    · intro M _ N _ h
      funext i j
      exact Fin.ext (congrFun h (i, j))
    · intro f hf
      obtain ⟨hs, hle⟩ := (mem_good f).mp hf
      refine ⟨fun i j => ⟨f (i, j), Nat.lt_succ_of_le (hle (i, j))⟩, ?_, rfl⟩
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rwa [Fintype.sum_prod_type] at hs
  rw [hg, ← hbc, card_sdiff_add_card_eq_card hb, card_tuples, show n + 5 + 3 = n + 8 by omega]

lemma closed (n : ℕ) (hn : 3 < n) :
    6 * (a n : ℤ) = -504 + 146 * n + 21 * n ^ 2 + n ^ 3 := by
  have h := Nat.ascFactorial_eq_factorial_mul_choose (n + 5) 3
  rw [← count n hn] at h
  simp only [Nat.ascFactorial_succ, Nat.ascFactorial_zero, Nat.mul_one] at h
  norm_num [Nat.factorial] at h
  zify at h
  linear_combination -h

lemma recurrence (n : ℕ) (hn : 7 < n) :
    (a n : ℤ) = 4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4) := by
  have h₀ := closed n (by omega)
  have h₁ := closed (n - 1) (by omega)
  have h₂ := closed (n - 2) (by omega)
  have h₃ := closed (n - 3) (by omega)
  have h₄ := closed (n - 4) (by omega)
  push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega),
    Nat.cast_sub (show 3 ≤ n by omega), Nat.cast_sub (show 4 ≤ n by omega)] at h₁ h₂ h₃ h₄
  have h : 6 * ((a n : ℤ) - (4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4))) = 0 := by
    linear_combination h₀ - 4 * h₁ + 6 * h₂ - 4 * h₃ + h₄
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma initial :
    (a 0 : ℤ) = 0 ∧ (a 1 : ℤ) = 0 ∧ (a 2 : ℤ) = 4 ∧ (a 3 : ℤ) = 31 ∧
    (a 4 : ℤ) = 80 ∧ (a 5 : ℤ) = 146 ∧ (a 6 : ℤ) = 224 ∧ (a 7 : ℤ) = 315 := by
  have h₄ := closed 4 (by decide)
  have h₅ := closed 5 (by decide)
  have h₆ := closed 6 (by decide)
  have h₇ := closed 7 (by decide)
  norm_num at h₄ h₅ h₆ h₇
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by omega, by omega, by omega, by omega⟩

lemma series :
    mk (fun n => (a n : ℤ)) * (1 - X) ^ 4 =
      (X ^ 2 * (4 + 15 * X - 20 * X ^ 2 - 4 * X ^ 3 + 6 * X ^ 5) : PowerSeries ℤ) := by
  let A := mk (fun n => (a n : ℤ))
  change A * (1 - X) ^ 4 = _
  have hl : A * (1 - X) ^ 4 =
      A - C 4 * (A * X ^ 1) + C 6 * (A * X ^ 2) - C 4 * (A * X ^ 3) + A * X ^ 4 := by
    simp only [map_ofNat]
    ring
  have hr : (X ^ 2 * (4 + 15 * X - 20 * X ^ 2 - 4 * X ^ 3 + 6 * X ^ 5) : PowerSeries ℤ) =
      C 4 * X ^ 2 + C 15 * X ^ 3 - C 20 * X ^ 4 - C 4 * X ^ 5 + C 6 * X ^ 7 := by
    simp only [map_ofNat]
    ring
  rw [hl, hr]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow]
  simp only [coeff_mul_X_pow', A, coeff_mk]
  by_cases hn : 7 < n
  · rw [if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega),
      if_pos (show 3 ≤ n by omega), if_pos (show 4 ≤ n by omega),
      if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 3 by omega),
      if_neg (show n ≠ 4 by omega), if_neg (show n ≠ 5 by omega), if_neg (show n ≠ 7 by omega)]
    linear_combination recurrence n hn
  · obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := initial
    interval_cases n <;>
      simp only [Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceSubDiff, if_true, if_false,
        h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇] <;> norm_num

end OMA.P_oeis_a210377_c2

open OMA.P_oeis_a210377_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a210377_c2.main :=
  ⟨series, closed, recurrence⟩
