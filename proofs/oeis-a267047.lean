import OMAStatements.S_oeis_a267047
import Mathlib

open OMA.S_oeis_a267047 PowerSeries Finset

set_option maxHeartbeats 2000000 in
lemma S (t : ℕ) (i : ℤ) : state t i = decide ((t = 0 ∧ i = 0) ∨ (t = 1 ∧ i ≠ 0) ∨
    (t = 2 ∧ (i = -1 ∨ i = 1)) ∨ (3 ≤ t ∧ t % 2 = 1 ∧ (i ≤ -2 ∨ 2 ≤ i)) ∨
    (4 ≤ t ∧ t % 2 = 0 ∧ -2 ≤ i ∧ i ≤ 2)) := by
  induction t generalizing i with
  | zero => simp [state]
  | succ t ih =>
    have e : ∀ l c r, eca 91 l c r = (!c && !r || !l && r || l && !r) := by decide
    rw [Bool.eq_iff_iff, state, e, ih, ih, ih]
    simp
    omega

lemma B (t : ℕ) (h : 2 < t) : (black t : ℤ) = if t % 2 = 0 then 5 else 2 * (t : ℤ) - 2 := by
  unfold black
  simp only [S]
  rcases Nat.mod_two_eq_zero_or_one t with h2 | h2
  · rw [show (range (2 * t + 1)).filter _ = Ico (t - 2) (t + 3) by ext k; simp; omega]
    simp [h2]
    omega
  · rw [show (range (2 * t + 1)).filter _ = range (2 * t + 1) \ Ico (t - 1) (t + 2) by
      ext k; simp; omega, card_sdiff_of_subset (by intro k; simp; omega)]
    simp [h2]
    omega

lemma K (n : ℕ) (hn : 1 < n) :
    2 * (a n : ℤ) = n ^ 2 + 4 * n - (-1) ^ n * (n - 3) - 3 := by
  induction n, hn using Nat.le_induction with
  | base => simp [a, sum_range_succ, show black 0 = 1 by decide, show black 1 = 2 by decide,
    show black 2 = 2 by decide]
  | succ n hn ih =>
    have e : a (n + 1) = a n + black (n + 1) := sum_range_succ _ _
    rw [e]
    push_cast
    rw [B _ (by omega), pow_succ (-1 : ℤ)]
    rcases Nat.even_or_odd n with h | h
    · rw [if_neg (by rw [Nat.even_iff] at h; omega), h.neg_one_pow]
      rw [h.neg_one_pow] at ih
      push_cast [Nat.succ_eq_add_one]
      linear_combination ih
    · rw [if_pos (by rw [Nat.odd_iff] at h; omega), h.neg_one_pow]
      rw [h.neg_one_pow] at ih
      push_cast [Nat.succ_eq_add_one]
      linear_combination ih

lemma R (n : ℕ) (hn : 6 < n) :
    (a n : ℤ) = a (n - 1) + 2 * a (n - 2) - 2 * a (n - 3) - a (n - 4) + a (n - 5) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  have := K (m + 7) (by omega); have := K (m + 6) (by omega); have := K (m + 5) (by omega)
  have := K (m + 4) (by omega); have := K (m + 3) (by omega); have := K (m + 2) (by omega)
  simp only [pow_add, Nat.reduceSubDiff] at *
  push_cast at *
  linarith

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a267047.main := by
  refine ⟨K, R, ?_⟩
  ring_nf
  ext (_|_|_|_|_|_|_|m) <;>
    simp [-eq_intCast,←map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',Nat.add_assoc] <;> try decide
  have h := R (m+7) (by omega)
  simp at h
  omega
