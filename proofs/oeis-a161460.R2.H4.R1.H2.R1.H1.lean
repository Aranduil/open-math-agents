import OMAReductions.R_oeis_a161460_R2_H4_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex
-- Source: odd_card_divisors_iff_isSquare from the R2 reduction

/- Every pair (k, k + 1) with 301 ≤ k ≤ 600 and neither entry a square
has a second occurrence of its divisor counts. We do not need the lower bounds on the counts.
For both the inputs and their witnesses, n < 39². Count the divisors below
39 directly and count larger ones at their complementary small divisor. -/

open Finset OMA.R_oeis_a161460_R2

namespace NeighbourCounts

private def large (d : ℕ) : ℕ := if d < 39 then 0 else 1

private def count (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => count n k + if n % k = 0 then 1 + large (n / k) else 0

private theorem count_sum (n k : ℕ) :
    count n k = ∑ d ∈ range k, if d ∣ n then 1 + large (n / d) else 0 := by
  induction k with
  | zero => simp [count]
  | succ k ih =>
    rw [count, ih, sum_range_succ]
    simp only [Nat.dvd_iff_mod_eq_zero]

private def tau (n : ℕ) := count n 39

private theorem correct {n : ℕ} (hn : 0 < n) (hb : n < 39 * 39) :
    n.divisors.card = tau n := by
  have small : (range 39).filter (· ∣ n) = n.divisors.filter (· < 39) := by
    ext d
    simp [Nat.mem_divisors, hn.ne', and_comm]
  have swap : (∑ d ∈ n.divisors.filter (· < 39), large (n / d)) =
      ∑ d ∈ n.divisors, large d := by
    rw [← Nat.sum_div_divisors n large]
    apply sum_subset (filter_subset _ _)
    intro d hd h
    have hbd : 39 ≤ d := le_of_not_gt fun hlt => h (mem_filter.mpr ⟨hd, hlt⟩)
    have hq : n / d < 39 := (Nat.div_lt_iff_lt_mul (Nat.pos_of_mem_divisors hd)).mpr
      (hb.trans_le (Nat.mul_le_mul_left 39 hbd))
    exact if_pos hq
  rw [tau, count_sum, ← sum_filter, small, sum_add_distrib, swap, sum_filter,
    ← sum_add_distrib]
  calc
    _ = ∑ _d ∈ n.divisors, (1 : ℕ) := by simp
    _ = _ := by
      apply sum_congr rfl
      intro d _
      by_cases h : d < 39 <;> simp [large, h]

-- A zero marks a square on one side of the pair.
private def row : ℕ → List ℕ
  | 0 => [14, 14, 111, 176, 95, 60, 59, 84, 39, 30, 167, 210, 5, 95, 260,
          12, 23, 54, 447, 1472, 39, 54, 0, 0, 20, 14, 39, 54, 119, 210]
  | 1 => [11, 44, 20, 14, 527, 240, 11, 20, 95, 84, 95, 84, 39, 104, 54,
          6, 59, 60, 59, 608, 459, 60, 23, 54, 27, 153, 54, 6, 419, 0]
  | 2 => [0, 27, 275, 84, 39, 30, 47, 656, 153, 54, 95, 60, 23, 104, 104,
          54, 119, 210, 59, 84, 14, 6, 167, 594, 54, 27, 44, 12, 167, 216]
  | 3 => [95, 84, 14, 14, 287, 180, 5, 39, 0, 0, 23, 54, 27, 175, 272,
          54, 119, 210, 23, 54, 27, 20, 95, 84, 95, 84, 39, 30, 359, 540]
  | 4 => [5, 27, 153, 152, 153, 54, 27, 153, 104, 30, 239, 240, 23, 104, 152,
          20, 39, 30, 167, 0, 0, 30, 59, 84, 14, 14, 319, 192, 179, 252]
  | 5 => [27, 20, 14, 39, 615, 210, 5, 39, 351, 60, 167, 210, 47, 272, 54,
          6, 179, 252, 39, 54, 39, 54, 39, 152, 275, 260, 20, 6, 359, 504]
  | 6 => [14, 39, 0, 0, 95, 60, 23, 54, 95, 60, 59, 84, 39, 351, 975,
          176, 39, 30, 59, 84, 14, 6, 359, 480, 39, 152, 44, 12, 167, 216]
  | 7 => [111, 272, 54, 14, 95, 84, 39, 54, 119, 210, 59, 60, 11, 275, 84,
          14, 335, 0, 0, 152, 275, 84, 39, 54, 39, 54, 14, 27, 1175, 420]
  | 8 => [5, 14, 95, 84, 119, 210, 11, 44, 275, 84, 119, 216, 14, 39, 152,
          12, 59, 84, 335, 1104, 54, 6, 59, 84, 14, 111, 272, 30, 167, 210]
  | 9 => [59, 84, 39, 152, 0, 0, 11, 20, 95, 84, 39, 54, 39, 351, 84,
          6, 179, 252, 39, 54, 111, 112, 167, 384, 152, 20, 39, 30, 359, 420]
  | _ => []

private theorem checked (j : Fin 10) : ∀ i : Fin 30,
    let k := 301 + 30 * j.val + i.val
    let m := (row j.val).getD i.val 0
    tau k % 2 = 0 → tau (k + 1) % 2 = 0 →
    0 < m ∧ m < 1500 ∧ m ≠ k ∧ tau m = tau k ∧ tau (m + 1) = tau (k + 1) := by
  fin_cases j <;> decide +kernel

private theorem even_count {n : ℕ} (lo : 0 < n) (hi : n < 39 * 39) (ns : ¬ IsSquare n) :
    tau n % 2 = 0 := by
  rw [← correct lo hi, ← Nat.even_iff, ← Nat.not_odd_iff_even, odd_card_divisors_iff_isSquare lo.ne']
  exact ns

end NeighbourCounts

open NeighbourCounts

theorem OMA.solution : OMA.R_oeis_a161460_R2_H4_R1_H2_R1.H1 := by
  intro k lo hi ns nt _ _ _
  let j : Fin 10 := ⟨(k - 301) / 30, by omega⟩
  let i : Fin 30 := ⟨(k - 301) % 30, by omega⟩
  have e : 301 + 30 * j.val + i.val = k := by dsimp [j, i]; omega
  have h := checked j i
  dsimp only at h
  rw [e] at h
  obtain ⟨hp, hb, ne, u, v⟩ := h (even_count (by omega) (by omega) ns)
    (even_count (by omega) (by omega) nt)
  refine ⟨(row j.val).getD i.val 0, hp, ne, ?_, ?_⟩
  · rw [correct hp (by omega), correct (n := k) (by omega) (by omega)]
    exact u
  · rw [correct (n := (row j.val).getD i.val 0 + 1) (by omega) (by omega),
      correct (n := k + 1) (by omega) (by omega)]
    exact v
