import OMAStatements.S_oeis_a000629

/-! The binomial transform of a Stirling column is the next column, shifted one row.
This follows the column argument of @iakovnv, @MMexicann and @wchen-ai. -/

open Nat Finset OMA.S_oeis_a000629

private theorem column (n k : ℕ) :
    ∑ j ∈ range (n + 1), n.choose j * stirlingSecond j k = stirlingSecond (n + 1) (k + 1) := by
  induction n generalizing k with
  | zero => simp [stirlingSecond]
  | succ n ih =>
    apply (sum_choose_succ_mul (fun j _ => stirlingSecond j k) n).trans
    obtain _ | k := k
    · simp [ih, stirlingSecond]
    rw [stirlingSecond_succ_succ (n + 1)]
    simp [ih, stirlingSecond_succ_succ _ k, mul_add, mul_left_comm _ (k + 1),
      sum_add_distrib, ← mul_sum]
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a000629.main := by
  intro n
  simp_rw [necklaceCount, triangleEntry, orderedPartitionCount, ← column n, sum_mul, mul_assoc]
  -- Sum by the number of finishers, then reflect to the number of fallen horses.
  rw [sum_comm, ← sum_range_reflect _ (n + 1)]
  refine sum_congr rfl fun i hi => ?_
  simp at hi
  rw [Nat.add_sub_cancel, ← mul_sum, choose_symm hi]
  congr 1
  -- A partition of i points into more than i blocks contributes zero.
  symm
  apply sum_subset (range_mono (by omega))
  intro j _ hj
  simp_all [stirlingSecond_eq_zero_of_lt]
