import OMAStatements.S_oeis_a054117

namespace OMA.S_oeis_a054117

open Finset

/-- Deleting the first summand from every nonconstant entry recovers
the preceding row, so the row sums satisfy a first-order recurrence. -/
lemma row (n : ℕ) : r (n+2) = (n+3) * r (n+1) := by
  have shift (k : ℕ) : ∑ j ∈ range (k+2), r (n+1-j) =
      (∑ j ∈ range (k+1), r (n-j)) + r (n+1) := by
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ, Nat.sub_zero]
  rw [r.eq_2 (n+1), sum_range_succ', sum_congr rfl (fun k _ => shift k),
    sum_add_distrib, sum_const, card_range, smul_eq_mul, sum_range_one, Nat.sub_zero]
  nlinarith [r.eq_2 n]

lemma a_diff (n : ℕ) (hn : 4 ≤ n) : a n = a (n - 1) + (r (n - 1) : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  simp only [a, T, Nat.reduceSubDiff, show m + 2 ≠ 0 by omega, show m + 1 ≠ 0 by omega, if_false,
    ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  rw [sum_range_succ']
  norm_cast
  congr 1
  exact sum_congr rfl fun i _ => by congr 1; omega

end OMA.S_oeis_a054117

theorem OMA.solution : type_of% @OMA.S_oeis_a054117.main := fun n hn => by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [OMA.S_oeis_a054117.a_diff (m+5) (by omega), OMA.S_oeis_a054117.a_diff (m+5-1) (by omega)]
  simp only [Nat.reduceSubDiff]
  rw [OMA.S_oeis_a054117.row (m+2)]
  push_cast
  ring
