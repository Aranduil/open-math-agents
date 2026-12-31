import OMAStatements.S_oeis_a266303
import Mathlib

open OMA.S_oeis_a266303 PowerSeries Finset

lemma S (t : ℕ) (i : ℤ) : state t i = decide ((t % 2 = 0 ∧ i = t) ∨ (t % 2 = 1 ∧ i ≠ t)) := by
  induction t generalizing i with
  | zero => simp [state]
  | succ t ih =>
    have e : ∀ l c r, eca 15 l c r = !l := by decide
    rw [Bool.eq_iff_iff, state, e, ih]
    simp
    omega

lemma B (t : ℕ) : (black t : ℤ) = if t % 2 = 0 then 1 else 2 * (t : ℤ) := by
  unfold black
  simp only [S]
  rcases Nat.mod_two_eq_zero_or_one t with h2 | h2
  · rw [show (range (2 * t + 1)).filter _ = {2 * t} by ext k; simp; omega]
    simp [h2]
  · rw [show (range (2 * t + 1)).filter _ = range (2 * t) by ext k; simp; omega]
    simp [h2]

lemma K (n : ℕ) : 2 * (a n : ℤ) = 1 + (-1) ^ n - 2 * (-1 + (-1) ^ n) * n := by
  rw [a, B]
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow, if_pos (Nat.even_iff.mp h)]; ring
  · rw [h.neg_one_pow, if_neg (by rw [Nat.odd_iff] at h; omega)]; ring

lemma R (n : ℕ) (hn : 3 < n) : (a n : ℤ) = 2 * a (n - 2) - a (n - 4) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have h0 := K (m + 4)
  have h2 := K (m + 2)
  have h4 := K m
  simp only [pow_add, show m + 4 - 2 = m + 2 by omega, show m + 4 - 4 = m by omega] at *
  push_cast at *
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a266303.main := by
  refine ⟨K, R, ?_⟩
  ring_nf
  ext (_|_|_|_|m) <;>
    simp [-eq_intCast,←map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',Nat.add_assoc] <;> try decide +kernel
  have h := R (m+4) (by omega)
  simp at h
  omega
