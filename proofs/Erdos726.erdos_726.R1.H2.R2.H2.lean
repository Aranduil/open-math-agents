import OMAReductions.R_Erdos726_erdos_726_R1_H2_R2
import Mathlib

-- Step Erdos726.erdos_726.R1.H2.R2.H2: Reciprocal mass of primes in the high band is (1/4) log k + o(log k), via Mertens second theorem with O(1) error from Legendre bounds and summation by parts
-- Credit: @jacobtop-tcg

namespace OMA.JF726

open Finset Real
open scoped Nat

noncomputable def A (n : ℕ) : ℝ := ∑ p ∈ n.primesLE, log p / p
noncomputable def S (n : ℕ) : ℝ := ∑ p ∈ n.primesLE, 1 / (p:ℝ)
noncomputable def E (n : ℕ) : ℝ := S n - A n / log n - log (log n)
noncomputable def R (m : ℕ) : ℝ := log m / (m * (m - 1))
noncomputable def K : ℝ := 3 + ∑' m, R m

lemma R_nonneg (m : ℕ) : 0 ≤ R m :=
  div_nonneg (log_natCast_nonneg m) (by cases m <;> simp <;> positivity)

lemma R_sum : Summable R := by
  refine .of_nonneg_of_le R_nonneg (fun m => ?_)
    ((summable_nat_rpow.2 (by norm_num : -(3/2) < (-1:ℝ))).mul_left 4)
  obtain h | h := le_or_gt 2 m
  · have h2 : (2:ℝ) ≤ m := by exact_mod_cast h
    have h0 : (0:ℝ) < m := by linarith
    have hl := log_natCast_le_rpow_div m (show (0:ℝ) < 1/2 by norm_num)
    have e : (m:ℝ)^(1/2:ℝ) = m^(-(3/2):ℝ) * m^2 := by
      rw [← rpow_natCast, ← rpow_add h0]; norm_num
    rw [R, div_le_iff₀ (by nlinarith)]
    nlinarith [mul_nonneg (mul_nonneg (rpow_nonneg h0.le (-(3/2))) h0.le) (sub_nonneg.2 h2)]
  · interval_cases m <;> simp [R]

lemma log_fact (n : ℕ) : log (n !) = ∑ p ∈ n.primesLE, (n !).factorization p * log p := by
  rw [log_nat_eq_sum_factorization]
  refine Finsupp.sum_of_support_subset _ (fun p hp => ?_) _ (by simp)
  rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
  exact Nat.mem_primesLE.2 ⟨hp.1.dvd_factorial.1 hp.2.1, hp.1⟩

lemma A_bound (n : ℕ) (hn : 1 ≤ n) : |A n - log n| ≤ K := by
  have h0 : (0:ℝ) < n := by exact_mod_cast hn
  have hup : n * A n - ∑ p ∈ n.primesLE, log p ≤ log (n !) := by
    rw [log_fact, A, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun p hp => ?_
    have h := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).2
      (Nat.factorial_dvd_factorial (Nat.mul_div_le n p)) p
    rw [Nat.factorization_factorial_mul (Nat.prime_of_mem_primesLE hp)] at h
    have h1 := Nat.sub_one_lt_floor ((n:ℝ)/p)
    rw [Nat.floor_div_eq_div] at h1
    calc (n:ℝ) * (log p / p) - log p = (n/p - 1) * log p := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (h1.le.trans (Nat.cast_le.2 (le_add_self.trans h)))
        (log_natCast_nonneg p)
  have hlo : log (n !) ≤ n * A n + n * ∑ p ∈ n.primesLE, R p := by
    rw [log_fact, A, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    have hp' := Nat.prime_of_mem_primesLE hp
    have h1 : (0:ℝ) < p - 1 := sub_pos.2 (by exact_mod_cast hp'.one_lt)
    have h2 : (0:ℝ) < p := by exact_mod_cast hp'.pos
    have h := (Nat.cast_le (α := ℝ)).2 (Nat.factorization_factorial_le_div_pred hp' n)
      |>.trans Nat.cast_div_le
    rw [Nat.cast_pred hp'.pos] at h
    refine (mul_le_mul_of_nonneg_right h (log_natCast_nonneg p)).trans_eq ?_
    rw [R]; field_simp; ring
  have hθ := Chebyshev.theta_le_log4_mul_x (x := n) n.cast_nonneg
  rw [Chebyshev.theta_eq_sum_primesLE_log] at hθ
  have h4 : log 4 ≤ 3 := (log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hs : log (n !) ≤ n * log n := by
    rw [← log_pow]; exact log_le_log (by positivity) (by exact_mod_cast n.factorial_le_pow)
  have hl := (log_le_iff_le_exp (by positivity)).2 (pow_div_factorial_le_exp (n:ℝ) h0.le n)
  rw [log_div (by positivity) (by positivity), log_pow] at hl
  have hR := mul_le_mul_of_nonneg_left (R_sum.sum_le_tsum n.primesLE fun m _ => R_nonneg m) h0.le
  rw [abs_le, K]
  constructor <;> refine le_of_mul_le_mul_left ?_ h0
  · linarith
  · nlinarith [mul_le_mul_of_nonneg_right h4 h0.le, mul_nonneg h0.le (tsum_nonneg R_nonneg : 0 ≤ ∑' m, R m)]

lemma sum_succ (f : ℕ → ℝ) (M : ℕ) : ∑ p ∈ (M+1).primesLE, f p =
    ∑ p ∈ M.primesLE, f p + if (M+1).Prime then f (M+1) else 0 := by
  simp only [Nat.primesLE_eq_filter_range, sum_filter, sum_range_succ _ (M+1)]

lemma E_bound (n M : ℕ) (hn : 2 ≤ n) (hM : n ≤ M) :
    |E M - E n| ≤ (K+1) * (1 / log n - 1 / log M) := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
    have hMR : (2:ℝ) ≤ M := by exact_mod_cast hn.trans hM
    have hL : 0 < log M := log_pos (by linarith)
    have hLL : log M ≤ log (M+1) := log_le_log (by linarith) (by linarith)
    have hL' := hL.trans_le hLL
    have h := log_le_log (by positivity) (show (M:ℝ)+1 ≤ M*2 by linarith)
    rw [log_mul (by positivity) two_ne_zero] at h
    have hL1 : log (M+1) - log M ≤ 1 := by linarith [log_two_lt_d9]
    have := hL.ne'
    have := hL'.ne'
    have e : E (M+1) - E M = A M * (1/log M - 1/log (M+1))
        - (log (log (M+1)) - log (log M)) := by
      rw [E, E, S, S, A, A, sum_succ, sum_succ]
      push_cast
      split_ifs <;> field_simp <;> ring
    have x0 := div_pos hL' hL
    have g1 := one_sub_inv_le_log_of_pos x0
    have g2 := log_le_sub_one_of_pos x0
    rw [log_div hL'.ne' hL.ne', inv_div] at g1
    rw [log_div hL'.ne' hL.ne'] at g2
    have e1 : 1 - log M / log (M+1) = log M * (1/log M - 1/log (M+1)) := by field_simp
    have e2 : log (M+1) / log M - 1 = log (M+1) * (1/log M - 1/log (M+1)) := by field_simp
    have hd : 0 ≤ 1/log M - 1/log (M+1) := sub_nonneg.2 (one_div_le_one_div_of_le hL hLL)
    obtain ⟨a1, a2⟩ := abs_le.1 (A_bound M (by omega))
    have hs : |E (M+1) - E M| ≤ (K+1) * (1/log M - 1/log (M+1)) := by
      rw [e, abs_le]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_right a1 hd,
        mul_le_mul_of_nonneg_right a2 hd, mul_le_mul_of_nonneg_right hL1 hd]
    push_cast
    linarith [abs_sub_le (E (M+1)) (E M) (E n)]

lemma band (k j : ℕ) (hk : 625 ≤ k) (hx : 2^k + j*(k+1)^2 < 2^(k+1)) :
    |(∑ p ∈ (range (2^k + j*(k+1)^2+1)).filter (fun p : ℕ => p.Prime ∧ (k+3)^4<p ∧ 2^(k.sqrt.sqrt^3)<p), (1:ℝ)/p) - (1:ℝ)/4*log k| ≤ 3*K+4 := by
  obtain ⟨s, hs⟩ : ∃ s, s = k.sqrt.sqrt := ⟨_, rfl⟩
  have hxk : 2^k ≤ 2^k + j*(k+1)^2 := Nat.le_add_right _ _
  rw [← hs]
  generalize 2^k + j*(k+1)^2 = x at hx hxk ⊢
  have hs5 : 5 ≤ s := hs ▸ Nat.le_sqrt.2 (Nat.le_sqrt.2 (by omega))
  have a : s^2 ≤ k.sqrt := hs ▸ Nat.sqrt_le' _
  have b : k.sqrt < (s+1)^2 := hs ▸ Nat.lt_succ_sqrt' _
  have hs4 : s^4 ≤ k := by
    have := (Nat.pow_le_pow_left a 2).trans (Nat.sqrt_le' k); rwa [← pow_mul] at this
  have hk4 : k < (s+1)^4 := by
    have := (Nat.lt_succ_sqrt' k).trans_le (Nat.pow_le_pow_left b 2); rwa [← pow_mul] at this
  have h3 : k+3 ≤ 2^(4*s+1) := by
    have h : (s+1)^4 ≤ 2^(4*s) := by
      rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self 4
    have := Nat.one_lt_two_pow (n := 4*s) (by omega)
    rw [pow_succ]; omega
  have hBT : (k+3)^4 < 2^(s^3) := by
    refine (Nat.pow_le_pow_left h3 4).trans_lt ?_
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right one_lt_two (by nlinarith [Nat.mul_le_mul_right s (Nat.mul_le_mul hs5 hs5)])
  have hTx : 2^(s^3) ≤ x :=
    (Nat.pow_le_pow_right two_pos ((Nat.pow_le_pow_right (by omega) (by norm_num : 3 ≤ 4)).trans hs4)).trans hxk
  have hT4 : 2^2 ≤ 2^(s^3) :=
    Nat.pow_le_pow_right two_pos ((by omega : 2 ≤ s).trans (Nat.le_self_pow (by norm_num) s))
  have hlT : log ((2^(s^3) : ℕ):ℝ) = (s:ℝ)^3 * log 2 := by simp [log_pow]
  generalize 2^(s^3) = T at hlT hBT hTx hT4 ⊢
  have sum : ∑ p ∈ (range (x+1)).filter (fun p : ℕ => p.Prime ∧ (k+3)^4<p ∧ T<p), (1:ℝ)/p
      = S x - S T := by
    rw [S, S, ← sum_sdiff_eq_sub (show T.primesLE ⊆ x.primesLE from
      filter_subset_filter _ (range_mono (by omega)))]
    congr 1
    ext p
    simp only [mem_filter, mem_sdiff, mem_range, Nat.mem_primesLE]
    by_cases h : p.Prime <;> simp [h] <;> omega
  have hT1 : 1 ≤ log T := (le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < T))).2
    (exp_one_lt_three.le.trans (by exact_mod_cast (by omega : 3 ≤ T)))
  have q : ∀ n, T ≤ n → |A n / log n - 1| ≤ K := by
    intro n hn
    have h1 : 1 ≤ log n :=
      hT1.trans (log_le_log (by exact_mod_cast (by omega : 0 < T)) (by exact_mod_cast hn))
    have h0 : (0:ℝ) < log n := by linarith
    rw [div_sub_one h0.ne', abs_div, abs_of_pos h0]
    exact (div_le_self (abs_nonneg _) h1).trans (A_bound n (by omega))
  have hK := (abs_nonneg _).trans (A_bound T (by omega))
  have hE : |E x - E T| ≤ K+1 := (E_bound T x (by omega) hTx).trans (mul_le_of_le_one_right
    (by linarith) (by linarith [one_div_le_one_div_of_le one_pos hT1,
      one_div_nonneg.2 (log_natCast_nonneg x)]))
  have hx0 : (0:ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hkR : (625:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have hsR : (0:ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have l2 : (0:ℝ) < log 2 := log_pos one_lt_two
  have x1 := log_le_log (by positivity) (show (2:ℝ)^k ≤ x by exact_mod_cast hxk)
  have x2 := log_le_log hx0 (show (x:ℝ) ≤ 2^(k+1) by exact_mod_cast hx.le)
  rw [log_pow] at x1 x2
  push_cast at x2
  have y1 := log_le_log (mul_pos hk0 l2) x1
  have y2 := log_le_log ((mul_pos hk0 l2).trans_le x1)
    (show log x ≤ 2*(k*log 2) by nlinarith)
  rw [log_mul hk0.ne' l2.ne'] at y1
  rw [log_mul two_ne_zero (mul_pos hk0 l2).ne', log_mul hk0.ne' l2.ne'] at y2
  have t : log (log T) = 3 * log s + log (log 2) := by
    rw [hlT, log_mul (pow_pos hsR 3).ne' l2.ne', log_pow]; norm_num
  have z1 := log_le_log (pow_pos hsR 4) (show (s:ℝ)^4 ≤ k by exact_mod_cast hs4)
  have z2 := log_le_log hk0 (show (k:ℝ) ≤ (2*s)^4 by
    exact_mod_cast hk4.le.trans (Nat.pow_le_pow_left (by omega) 4))
  rw [log_pow] at z1 z2
  rw [log_mul two_ne_zero hsR.ne'] at z2
  push_cast at z1 z2
  have hqx := q x hTx
  have hqT := q T le_rfl
  rw [sum]
  rw [E, E] at hE
  rw [abs_le] at hE hqx hqT ⊢
  have := log_two_lt_d9
  constructor <;> linarith

end OMA.JF726

theorem OMA.solution : OMA.R_Erdos726_erdos_726_R1_H2_R2.H2 := by
  intro ε hε
  refine ⟨max 625 ⌈Real.exp ((3*OMA.JF726.K+4)/ε)⌉₊, fun k hk j hx => ?_⟩
  have h := (Nat.le_ceil _).trans (Nat.cast_le.2 ((le_max_right _ _).trans hk))
  have hk1 := (le_max_left _ _).trans hk
  rw [← Real.le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < k)), div_le_iff₀' hε] at h
  exact (OMA.JF726.band k j hk1 hx).trans h
