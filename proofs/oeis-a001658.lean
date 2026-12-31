import OMAStatements.S_oeis_a001658
open Finset Nat

/-!
# A001658: the nested sum for the sixth Fibonomial column

Source: the formula proposed by Dale Gerdemann on the OEIS entry A001658,
8 May 2016, as formalized by @Dugongue. The Fibonacci addition identity
gives an inhomogeneous recurrence between adjacent Fibonomial columns.
Unrolling it from the sixth column down to the first gives the five sums.
-/

namespace Fibnom

def col : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | k + 1, d + 1 =>
      fib (k + 2) * col (k + 1) d + fib d * col k (d + 1)
termination_by k d => k + d

theorem col_zero (k : ℕ) : col k 0 = 1 := by
  cases k <;> rw [col]

theorem col_step (k d : ℕ) :
    col (k + 1) (d + 1) = fib (k + 2) * col (k + 1) d + fib d * col k (d + 1) := by
  rw [col]

theorem col_one (d : ℕ) : col 1 d = fib (d + 1) := by
  induction d with
  | zero => simp [col_zero]
  | succ d ih =>
    rw [col_step 0, ih, fib_add_two (n := d)]
    simp [col, add_comm]

def segment : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, d => fib (d + 1) * segment k (d + 1)

theorem segment_right (k d : ℕ) :
    segment (k + 1) d = segment k d * fib (d + k + 1) := by
  induction k generalizing d with
  | zero => simp [segment]
  | succ k ih =>
    rw [segment, ih (d + 1), segment, mul_assoc]
    rw [show d + 1 + k + 1 = d + (k + 1) + 1 by omega]

theorem segment_eq (k d : ℕ) : segment k 0 * col k d = segment k d := by
  induction k generalizing d with
  | zero => simp [segment, col]
  | succ k ih =>
    induction d with
    | zero => rw [col_zero, mul_one]
    | succ d ihd =>
      have hseg := segment_right k 0
      simp only [zero_add] at hseg
      change segment (k + 1) 0 * col (k + 1) d =
        fib (d + 1) * segment k (d+1) at ihd
      rw [col_step, segment_right k (d+1),
        show d + 1 + k + 1 = d + (k + 1) + 1 by omega, fib_add d (k+1)]
      linear_combination fib (k+2) * ihd + fib d * fib (k+1) * ih (d+1) +
        fib d * col k (d+1) * hseg

theorem a_eq_col (n : ℕ) (h : 6 ≤ n) : OMA.S_oeis_a001658.a n = col 6 (n-6) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show 6 + d - 6 = d by omega]
  have eqden : (∏ r ∈ Finset.Icc 1 6, fib r) = segment 6 0 := by decide
  have pos : 0 < segment 6 0 := by decide
  have eqnum : (∏ r ∈ range 6, fib (6+d-r)) = segment 6 d := by
    simp (disch := omega) [prod_range_succ, segment, add_comm 6 d,
      add_sub_assoc, add_assoc]
    ac_rfl
  rw [OMA.S_oeis_a001658.a, eqden, eqnum, ← segment_eq, Nat.mul_div_cancel_left _ pos]

end Fibnom

namespace FibnomUnroll

theorem sum_row (row : ℕ → ℕ → ℕ)
    (base : ∀ k, row k 1 = 1)
    (step : ∀ k s, 2 ≤ k → 1 ≤ s → row k (s+1) =
      fib (k+1) * row k s + fib (s-1) * row (k-1) (s+1)) :
    ∀ k s, 2 ≤ k → 1 ≤ s →
      row k s = fib (k+1)^(s-1) +
        ∑ i ∈ Finset.Icc 3 s, fib (i-2)*row (k-1) i*fib (k+1)^(s-i) := by
  intro k s hk hs
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases hzero : s = 0
    · subst s
      simp [base]
    have hs' : 1 ≤ s := by omega
    rw [step k s hk hs', ih hs', mul_add, mul_sum]
    by_cases hone : s = 1
    · subst s
      simp
    rw [sum_Icc_succ_top (by omega : 3 ≤ s+1)]
    have ht :
        (∑ i ∈ Finset.Icc 3 s, fib (k+1) * (fib (i-2) * row (k-1) i * fib (k+1)^(s-i))) =
        ∑ i ∈ Finset.Icc 3 s, fib (i-2) * row (k-1) i * fib (k+1)^(s+1-i) := by
      apply sum_congr rfl
      intro i hi
      have := (mem_Icc.mp hi).2
      rw [show s+1-i = (s-i)+1 by omega, pow_succ]
      ring
    rw [ht]
    rw [show s+1-1 = (s-1)+1 by omega, pow_succ, show s+1-2=s-1 by omega]
    simp only [Nat.sub_self, pow_zero, mul_one]
    ring

end FibnomUnroll

open OMA.S_oeis_a001658 in
theorem OMA.solution : type_of% @OMA.S_oeis_a001658.main := by
  let row := fun k s : ℕ => Fibnom.col k (s-1)
  have step (k s : ℕ) (hk : 2 ≤ k) :
      row k s = fib (k+1)^(s-1) +
        ∑ t ∈ Finset.Icc 3 s, fib (t-2) * row (k-1) t * fib (k+1)^(s-t) := by
    by_cases hs : 1 ≤ s
    · refine FibnomUnroll.sum_row row Fibnom.col_zero ?_ k s hk hs
      intro j t hj ht
      obtain ⟨l,rfl⟩ := exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
      obtain ⟨d,rfl⟩ := exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
      exact Fibnom.col_step l d
    · simp [show s = 0 by omega, row, Fibnom.col_zero]
  have first (s : ℕ) (hs : 1 ≤ s) : row 1 s = fib s := by
    obtain ⟨d,rfl⟩ := exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
    exact Fibnom.col_one d
  intro n hn
  have ha : a n = row 6 (n-5) := by simpa [row, Nat.sub_sub] using Fibnom.a_eq_col n hn
  rw [ha]
  simp (disch := first | decide | (simp only [Finset.mem_Icc] at *; omega)) only
    [step, first, Nat.reduceSub, Nat.reduceAdd, mul_add, add_mul, mul_sum, sum_mul,
      mul_assoc, show n-5-1 = n-6 by omega, show ∀ i, n-5-i = n-i-5 by intros; omega]
