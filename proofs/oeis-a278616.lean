import OMAStatements.S_oeis_a278616

open Finset PowerSeries

-- Same argument as the merged proof (credited to @agchua): the level sums obey a linear recurrence.

namespace N10A278614
open OMA.S_oeis_a278616

def V (n : ℕ) (g : ℕ × ℕ × ℕ → ℕ) : ℕ := ∑ l ∈ Ico (2 ^ n) (2 ^ (n + 1)), g (T l)

theorem step (n : ℕ) (g : ℕ × ℕ × ℕ → ℕ) : V (n + 1) g = V n fun v => g (F0 v) + g (F1 v) := by
  simp only [V, pow_succ']
  have p : 1 ≤ 2^n := Nat.one_le_two_pow
  have h : 2^n ≤ 2*2^n := by omega
  suffices ∀ b, 2^n ≤ b → ∑ l ∈ Ico (2*2^n) (2*b), g (T l) =
      ∑ m ∈ Ico (2^n) b, (g (F0 (T m)) + g (F1 (T m))) from this _ h
  intro b h
  induction b, h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Nat.mul_succ, sum_Ico_succ_top (by omega : 2*2^n ≤ 2*k+1),
      sum_Ico_succ_top (by omega : 2*2^n ≤ 2*k), sum_Ico_succ_top hk, ih, add_assoc,
      T.eq_def (2*k), T.eq_def (2*k+1), dif_neg (by omega), dif_neg (by omega), if_pos (by omega),
      if_neg (by omega), show (2*k+1)/2 = k by omega, Nat.mul_div_cancel_left _ two_pos]

theorem aV (n : ℕ) : a n = V n fun v => v.1 + v.2.1 + v.2.2 := rfl

theorem a_rec (k : ℕ) : a (k + 3) = a (k + 2) + 4 * a (k + 1) + a k := by
  simp only [aV, step]
  simp only [V, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun l _ => by simp only [F0, F1]; ring

theorem a012 : a 0 = 3 ∧ a 1 = 8 ∧ a 2 = 21 := by
  have : T 1 = (1, 1, 1) := by rw [T]; rfl
  simp only [aV, step]
  simp [V, this, F0, F1]

end N10A278614

open OMA.S_oeis_a278616 N10A278614 in
theorem OMA.solution : type_of% @OMA.S_oeis_a278616.main := by
  rw [mul_comm]
  ext m
  match m with
  | 0 | 1 | 2 => simp [add_mul, sub_mul, mul_assoc, ← map_ofNat C, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_X, a012] <;> norm_num
  | k+3 =>
    have := congrArg (Nat.cast : ℕ → ℚ) (a_rec k)
    simp [sub_mul, add_mul, mul_assoc, ← map_ofNat C, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_X] at this ⊢
    linarith
