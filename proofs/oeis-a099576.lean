import OMAStatements.S_oeis_a099576
import Mathlib

namespace R099576

open OMA.S_oeis_a099576 Finset

theorem hs (n M : ℕ) : ∑ j ∈ range M, (n + j).choose n = (n + M).choose (n + 1) := by
  induction M with
  | zero => simp
  | succ M ih => rw [sum_range_succ, ih, ← add_assoc, Nat.choose_succ_succ' (n + M) n]; ring

theorem ha (n : ℕ) : a n = ∑ k ∈ range (n + 1), (n + 1 + k / 2).choose (n + 1) :=
  sum_congr rfl fun k _ => by
    rw [show n + 1 + k / 2 = n + (k / 2 + 1) by omega, ← hs]
    exact sum_congr rfl fun j _ => Nat.choose_symm_add.symm

theorem pair (f : ℕ → ℕ) (m : ℕ) : ∑ k ∈ range (2 * m), f (k / 2) = 2 * ∑ i ∈ range m, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
    simp only [sum_range_succ]
    rw [ih, show (2 * m + 1) / 2 = m by omega, show 2 * m / 2 = m by omega]
    ring

theorem a_even (m : ℕ) :
    a (2 * m) = 2 * (3 * m + 1).choose (2 * m + 2) + (3 * m + 1).choose (2 * m + 1) := by
  rw [ha, sum_range_succ, pair fun i => (2 * m + 1 + i).choose (2 * m + 1), hs,
    show 2 * m / 2 = m by omega, show 2 * m + 1 + m = 3 * m + 1 by ring]

theorem a_odd (m : ℕ) : a (2 * m + 1) = 2 * (3 * m + 3).choose (2 * m + 3) := by
  rw [ha, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pair fun i => (2 * (m + 1) + i).choose (2 * (m + 1)),
    hs, show 2 * (m + 1) + (m + 1) = 3 * m + 3 by ring, show 2 * (m + 1) + 1 = 2 * m + 3 by ring]

theorem qe (m : ℕ) :
    (a (2 * m) : ℚ) = (2 * m + 1) * (3 * m + 1).choose (2 * m + 1) / (m + 1) := by
  have h := Nat.choose_succ_right_eq (3 * m + 1) (2 * m + 1)
  rw [show 3 * m + 1 - (2 * m + 1) = m by omega] at h
  qify at h
  rw [eq_div_iff (by positivity), a_even]
  push_cast
  linear_combination h

end R099576

open R099576 in
theorem OMA.solution : type_of% @OMA.S_oeis_a099576.main := by
  intro n hn
  rw [← Int.cast_inj (α := ℚ)]
  push_cast
  have shift (m : ℕ) := qe (m + 1)
  have odd (m : ℕ) := a_odd (m + 1)
  obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m + 2 ∨ n = 2 * m + 3 := ⟨(n - 2) / 2, by omega⟩
  all_goals
    have h := shift m
    have k := odd m
    simp only [Nat.mul_succ, Nat.add_assoc] at h k
    simp only [Nat.reduceSubDiff, h, k, qe, a_odd]
    push_cast
    simp (disch := omega) only [Nat.cast_choose ℚ,
      show 3*m+1-(2*m+1) = m by omega, show 3*m+3-(2*m+3) = m by omega,
      show 3*m+4-(2*m+3) = m+1 by omega, show 3*m+6-(2*m+5) = m+1 by omega,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    field_simp
    ring
