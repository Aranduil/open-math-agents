import OMAStatements.S_oeis_a266256
import Mathlib

open OMA.S_oeis_a266256 PowerSeries Finset

lemma S (t : ℕ) (i : ℤ) : state t i = decide ((t = 0 ∧ i = 0) ∨ (t % 2 = 1 ∧ i ≠ t - 1 ∧ i ≠ t) ∨
    (t ≠ 0 ∧ t % 2 = 0 ∧ (i = t - 1 ∨ i = t))) := by
  induction t generalizing i with
  | zero => simp [state]
  | succ t ih =>
    have e : ∀ l c r, eca 11 l c r = (!l && (r || !c)) := by decide
    rw [Bool.eq_iff_iff, state, e, ih, ih, ih]
    simp
    omega

lemma B (t : ℕ) (h : 0 < t) : (black t : ℤ) = if t % 2 = 1 then 2 * (t : ℤ) - 1 else 2 := by
  unfold black
  simp only [S]
  rcases Nat.mod_two_eq_zero_or_one t with h2 | h2
  · rw [show (range (2 * t + 1)).filter _ = {2 * t - 1, 2 * t} by ext k; simp; omega,
      card_pair (by omega)]
    try simp [h2]
  · rw [show (range (2 * t + 1)).filter _ = range (2 * t - 1) by ext k; simp; omega]
    simp [h2]
    omega

lemma K (n : ℕ) (hn : 0 < n) : 2 * (a n : ℤ) = -2 * ((-1) ^ n - 1) * n + 3 * (-1) ^ n + 1 := by
  rw [a, B n hn, neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h] <;> ring

lemma R (n : ℕ) (hn : 4 < n) : (a n : ℤ) = 2 * a (n - 2) - a (n - 4) := by
  simp only [a, B _ (by omega : 0 < n), B _ (by omega : 0 < n - 2), B _ (by omega : 0 < n - 4)]
  split_ifs <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a266256.main := by
  refine ⟨K, R, ?_⟩
  ring_nf
  ext (_|_|_|_|_|m) <;>
    simp [-eq_intCast,←map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',Nat.add_assoc] <;> try decide +kernel
  have h := R (m+5) (by omega)
  simp at h
  omega
