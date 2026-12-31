import OMAStatements.S_oeis_a266664
import Mathlib

open OMA.S_oeis_a266664 PowerSeries Finset

lemma S (t : ℕ) (i : ℤ) : state t i = decide ((t = 0 ∧ i = 0) ∨ (t = 1 ∧ i ≠ 1) ∨
    (t ≠ 0 ∧ t % 2 = 0 ∧ (i = t - 1 ∨ i = t)) ∨ (3 ≤ t ∧ t % 2 = 1 ∧ i ≠ t - 1 ∧ i ≠ t)) := by
  induction t generalizing i with
  | zero => simp [state]
  | succ t ih =>
    have e : ∀ l c r, eca 47 l c r = (!c && r || !l) := by decide
    rw [Bool.eq_iff_iff, state, e, ih, ih, ih]
    simp
    omega

lemma B (t : ℕ) (h : 1 < t) : (white t : ℤ) = if t % 2 = 0 then 2 * (t : ℤ) - 1 else 2 := by
  unfold white
  simp only [S]
  rcases Nat.mod_two_eq_zero_or_one t with h2 | h2
  swap
  · rw [show (range (2 * t + 1)).filter _ = {2 * t - 1, 2 * t} by ext k; simp; omega,
      card_pair (by omega)]
    try simp [h2]
  · rw [show (range (2 * t + 1)).filter _ = range (2 * t - 1) by ext k; simp; omega]
    simp [h2]
    omega

lemma K (n : ℕ) (hn : 1 < n) : 2 * (a n : ℤ) = 2 * (-1) ^ n * n + 2 * n - 3 * (-1) ^ n + 1 := by
  rw [a, B n hn]
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow, if_pos (Nat.even_iff.mp h)]; ring
  · rw [h.neg_one_pow, if_neg (by rw [Nat.odd_iff] at h; omega)]; ring

lemma R (n : ℕ) (hn : 5 < n) : (a n : ℤ) = 2 * a (n - 2) - a (n - 4) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  have h0 := K (m + 6) (by omega)
  have h2 := K (m + 4) (by omega)
  have h4 := K (m + 2) (by omega)
  simp only [pow_add, show m + 6 - 2 = m + 4 by omega, show m + 6 - 4 = m + 2 by omega] at *
  push_cast at *
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a266664.main := by
  refine ⟨K, R, ?_⟩
  ring_nf
  ext (_|_|_|_|_|_|m) <;>
    simp [-eq_intCast,←map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',Nat.add_assoc] <;> try decide +kernel
  have h := R (m+6) (by omega)
  simp at h
  omega
