import OMAReductions.R_oeis_a007497_R1_H2_R1_H2_R1

-- Step oeis-a007497.R1.H2.R1.H2.R1.H1: the growth bound log a(n) <= 2 n log n for n > 55,
-- where a is A007497 (a 1 = 2, a (n+1) = sigma (a n)).
-- Idea: sigma(m) = sum of m/d over d | m <= m * H_m <= m * (1 + log m), so
-- log a(n+1) <= log a(n) + log (1 + log a(n)); induct from n = 2 (a 2 = 3) using log n <= n / 2.

open OMA.S_oeis_a007497 Real Finset
open ArithmeticFunction hiding log

namespace OMA.SigmaBound

/-- The elementary bound sigma(m) <= m * (1 + log m). -/
lemma sigma_le_mul_one_add_log (m : ℕ) :
    (sigma 1 m : ℝ) ≤ (m : ℝ) * (1 + log m) := by
  have h1 : (sigma 1 m : ℝ) = ∑ d ∈ m.divisors, (m : ℝ) / (d : ℝ) := by
    rw [sigma_one_apply, ← Nat.sum_div_divisors m (λ d ↦ d)]
    push_cast
    refine sum_congr rfl ?_
    intro d hd
    have hd0 : ((d : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
    rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) hd0]
  rw [h1]
  refine le_trans (b := ∑ d ∈ Icc 1 m, (m : ℝ) / d) ?_ ?_
  · apply sum_le_sum_of_subset_of_nonneg
    · exact fun d hd ↦ mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.divisor_le hd⟩
    · intros
      positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log m) (Nat.cast_nonneg m))
  simp [harmonic_eq_sum_Icc, mul_sum, div_eq_mul_inv]

/-- log n <= n / 2 for positive n. -/
lemma log_le_half (n : ℕ) (hn : 0 < n) : log n ≤ (n : ℝ) / 2 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  have h := log_le_sub_one_of_pos hpos
  rw [log_div hnpos.ne' (by norm_num)] at h
  linarith [log_two_lt_d9]

lemma a_pos : ∀ n : ℕ, 0 < a n
  | 0 => by simp [a]
  | 1 => by simp [a]
  | n + 2 => by
    have ih := a_pos (n + 1)
    change 0 < sigma 1 (a (n + 1))
    exact sigma_pos 1 _ (by omega)

/-- The growth bound, for every n >= 2. -/
lemma growth : ∀ n : ℕ, 2 ≤ n → log (a n) ≤ 2 * (n : ℝ) * log n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [show a 2 = 3 by decide]
    push_cast
    linarith [log_three_lt_d9, log_two_gt_d9]
  | succ n hn ih =>
    have hrec : a (n+1) = sigma 1 (a n) := by cases n <;> [omega; rfl]
    have hm := a_pos n
    have h1 : (1 : ℝ) ≤ a n := by exact_mod_cast hm
    have h0 := log_nonneg h1
    have hs : (0 : ℝ) < (sigma 1 (a n) : ℝ) := by exact_mod_cast sigma_pos 1 (a n) hm.ne'
    have h := log_le_log hs (sigma_le_mul_one_add_log (a n))
    rw [log_mul (by linarith) (by linarith)] at h
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h2 : (0 : ℝ) ≤ 2*n := by positivity
    have b : 1 + log (a n) ≤ ((n : ℝ) + 1) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left (log_le_half n (by omega)) h2]
    have hlog := log_le_log (by linarith) b
    rw [log_pow, Nat.cast_ofNat] at hlog
    have hmono : log n ≤ log ((n : ℝ) + 1) := log_le_log hn0 (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hmono h2
    rw [hrec]
    push_cast
    linarith

end OMA.SigmaBound

theorem OMA.solution : OMA.R_oeis_a007497_R1_H2_R1_H2_R1.H1 := by
  intro n hn
  exact OMA.SigmaBound.growth n (by omega)
