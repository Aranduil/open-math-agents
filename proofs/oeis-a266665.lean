import OMAStatements.S_oeis_a266665
import Mathlib

open OMA.S_oeis_a266665 PowerSeries Finset

lemma S (t : ℕ) (i : ℤ) : state t i = decide ((t = 0 ∧ i = 0) ∨ (t = 1 ∧ i ≠ 1) ∨
    (2 ≤ t ∧ t % 2 = 0 ∧ (i = t - 1 ∨ i = t)) ∨ (3 ≤ t ∧ t % 2 = 1 ∧ i ≠ t - 1 ∧ i ≠ t)) := by
  induction t generalizing i with
  | zero => simp [state]
  | succ t ih =>
    have e : ∀ l c r, eca 47 l c r = (!l || l && !c && r) := by decide
    rw [Bool.eq_iff_iff, state, e, ih, ih, ih]
    simp
    omega

lemma B (t : ℕ) (h : 1 < t) : (white t : ℤ) = if t % 2 = 0 then 2 * (t : ℤ) - 1 else 2 := by
  unfold white
  simp only [S]
  rcases Nat.mod_two_eq_zero_or_one t with h2 | h2
  · rw [show (range (2 * t + 1)).filter _ = range (2 * t + 1) \ Ico (2 * t - 1) (2 * t + 1) by
      ext k; simp; omega, card_sdiff_of_subset (by intro k; simp)]
    simp [h2]
    omega
  · rw [show (range (2 * t + 1)).filter _ = Ico (2 * t - 1) (2 * t + 1) by ext k; simp; omega]
    simp [h2]
    omega

lemma K (n : ℕ) (hn : 0 < n) :
    2 * (a n : ℤ) = n ^ 2 + 2 * n + (-1) ^ n * (n - 1) - 1 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [a, sum_range_succ, ← a]
    push_cast
    rw [B _ (by omega), pow_succ]
    rcases Nat.even_or_odd n with h | h <;>
      simp_all [h.neg_one_pow, Nat.even_iff, Nat.odd_iff, Nat.add_mod] <;> linear_combination ih

lemma R (n : ℕ) (hn : 5 < n) :
    (a n : ℤ) = a (n - 1) + 2 * a (n - 2) - 2 * a (n - 3) - a (n - 4) + a (n - 5) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  have := K (m + 6) (by omega); have := K (m + 5) (by omega); have := K (m + 4) (by omega)
  have := K (m + 3) (by omega); have := K (m + 2) (by omega); have := K (m + 1) (by omega)
  simp only [pow_add, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega,
    show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega] at *
  push_cast at *
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a266665.main := by
  refine ⟨K, R, ?_⟩
  ring_nf
  ext (_|_|_|_|_|_|m) <;>
    simp [-eq_intCast,←map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',Nat.add_assoc] <;> try decide
  have h := R (m+6) (by omega)
  simp at h
  omega
