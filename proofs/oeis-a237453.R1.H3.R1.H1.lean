import OMAReductions.R_oeis_a237453_R1_H3_R1
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum.Prime

-- Step oeis-a237453.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a237453.R1.H3.R1
-- Credit: @Stewasev

namespace OMA.P_oeis_a237453_R1_H3_R1_H1

private theorem bound_of_exp (n p k : ℕ) (hn : 0 < n)
    (hexp : ((272 : ℝ) / 100) ^ k < (5 * (n : ℝ)) ^ 4)
    (hsq : 16 * p ^ 2 < 2 * n * k ^ 2) :
    (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) := by
  have hn_pos : (0 : ℝ) < 5 * (n : ℝ) := by positivity
  have he1 : Real.exp 1 < (272 : ℝ) / 100 := by linarith [Real.exp_one_lt_d9]
  have hek : Real.exp (k : ℝ) < (5 * (n : ℝ)) ^ 4 := by
    have h1 : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [h1]
    exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos 1).le he1.le k) hexp
  have hlog4 : (k : ℝ) < Real.log ((5 * (n : ℝ)) ^ 4) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    exact hek
  rw [Real.log_pow] at hlog4
  push_cast at hlog4
  have hlog : (k : ℝ) / 4 < Real.log (5 * (n : ℝ)) := by linarith
  have hsqrt_pos : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hsqR : (16 : ℝ) * (p : ℝ) ^ 2 < 2 * (n : ℝ) * (k : ℝ) ^ 2 := by exact_mod_cast hsq
  have hlt1 : (p : ℝ) < Real.sqrt (2 * (n : ℝ)) * ((k : ℝ) / 4) := by
    have hrhs_nn : 0 ≤ Real.sqrt (2 * (n : ℝ)) * ((k : ℝ) / 4) := by positivity
    have hsq2 : (p : ℝ) ^ 2 < (Real.sqrt (2 * (n : ℝ)) * ((k : ℝ) / 4)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith
    nlinarith [sq_nonneg ((p : ℝ) - Real.sqrt (2 * (n : ℝ)) * ((k : ℝ) / 4))]
  exact lt_trans hlt1 (mul_lt_mul_of_pos_left hlog hsqrt_pos)

private theorem prime_2 : Nat.Prime 2 := by norm_num
private theorem pi_2 : Nat.primeCounting 2 = 1 := by decide
private theorem prime_3 : Nat.Prime 3 := by norm_num
private theorem pi_3 : Nat.primeCounting 3 = 2 := by decide
private theorem prime_5 : Nat.Prime 5 := by norm_num
private theorem pi_5 : Nat.primeCounting 5 = 3 := by decide
private theorem prime_7 : Nat.Prime 7 := by norm_num
private theorem pi_7 : Nat.primeCounting 7 = 4 := by decide
private theorem prime_11 : Nat.Prime 11 := by norm_num
private theorem pi_11 : Nat.primeCounting 11 = 5 := by decide
private theorem prime_13 : Nat.Prime 13 := by norm_num
private theorem pi_13 : Nat.primeCounting 13 = 6 := by decide
private theorem prime_17 : Nat.Prime 17 := by norm_num
private theorem pi_17 : Nat.primeCounting 17 = 7 := by decide
private theorem prime_19 : Nat.Prime 19 := by norm_num
private theorem pi_19 : Nat.primeCounting 19 = 8 := by decide
private theorem prime_23 : Nat.Prime 23 := by norm_num
private theorem pi_23 : Nat.primeCounting 23 = 9 := by decide
private theorem prime_29 : Nat.Prime 29 := by norm_num
private theorem pi_29 : Nat.primeCounting 29 = 10 := by decide
private theorem prime_31 : Nat.Prime 31 := by norm_num
private theorem pi_31 : Nat.primeCounting 31 = 11 := by decide
private theorem prime_37 : Nat.Prime 37 := by norm_num
private theorem pi_37 : Nat.primeCounting 37 = 12 := by decide
private theorem prime_43 : Nat.Prime 43 := by norm_num
private theorem pi_43 : Nat.primeCounting 43 = 14 := by decide
private theorem prime_47 : Nat.Prime 47 := by norm_num
private theorem pi_47 : Nat.primeCounting 47 = 15 := by decide
private theorem prime_59 : Nat.Prime 59 := by norm_num
private theorem pi_59 : Nat.primeCounting 59 = 17 := by decide
private theorem prime_67 : Nat.Prime 67 := by norm_num
private theorem pi_67 : Nat.primeCounting 67 = 19 := by decide
private theorem prime_71 : Nat.Prime 71 := by norm_num
private theorem pi_71 : Nat.primeCounting 71 = 20 := by decide
private theorem prime_83 : Nat.Prime 83 := by norm_num
private theorem pi_83 : Nat.primeCounting 83 = 23 := by decide
private theorem prime_89 : Nat.Prime 89 := by norm_num
private theorem pi_89 : Nat.primeCounting 89 = 24 := by decide

private theorem exp_k_6 (n : ℕ) (hn : 1 ≤ n) : ((272 : ℝ) / 100) ^ 6 < (5 * (n : ℝ)) ^ 4 := by
  have h0 : ((272 : ℝ) / 100) ^ 6 < (5 * (1 : ℝ)) ^ 4 := by norm_num
  have h1 : (5 * (1 : ℝ)) ^ 4 ≤ (5 * (n : ℝ)) ^ 4 := by
    gcongr
    exact_mod_cast hn
  exact lt_of_lt_of_le h0 h1
private theorem exp_k_9 (n : ℕ) (hn : 2 ≤ n) : ((272 : ℝ) / 100) ^ 9 < (5 * (n : ℝ)) ^ 4 := by
  have h0 : ((272 : ℝ) / 100) ^ 9 < (5 * (2 : ℝ)) ^ 4 := by norm_num
  have h1 : (5 * (2 : ℝ)) ^ 4 ≤ (5 * (n : ℝ)) ^ 4 := by
    gcongr
    exact_mod_cast hn
  exact lt_of_lt_of_le h0 h1
private theorem exp_k_10 (n : ℕ) (hn : 3 ≤ n) : ((272 : ℝ) / 100) ^ 10 < (5 * (n : ℝ)) ^ 4 := by
  have h0 : ((272 : ℝ) / 100) ^ 10 < (5 * (3 : ℝ)) ^ 4 := by norm_num
  have h1 : (5 * (3 : ℝ)) ^ 4 ≤ (5 * (n : ℝ)) ^ 4 := by
    gcongr
    exact_mod_cast hn
  exact lt_of_lt_of_le h0 h1
private theorem exp_k_11 (n : ℕ) (hn : 4 ≤ n) : ((272 : ℝ) / 100) ^ 11 < (5 * (n : ℝ)) ^ 4 := by
  have h0 : ((272 : ℝ) / 100) ^ 11 < (5 * (4 : ℝ)) ^ 4 := by norm_num
  have h1 : (5 * (4 : ℝ)) ^ 4 ≤ (5 * (n : ℝ)) ^ 4 := by
    gcongr
    exact_mod_cast hn
  exact lt_of_lt_of_le h0 h1
private theorem exp_k_12 (n : ℕ) (hn : 5 ≤ n) : ((272 : ℝ) / 100) ^ 12 < (5 * (n : ℝ)) ^ 4 := by
  have h0 : ((272 : ℝ) / 100) ^ 12 < (5 * (5 : ℝ)) ^ 4 := by norm_num
  have h1 : (5 * (5 : ℝ)) ^ 4 ≤ (5 * (n : ℝ)) ^ 4 := by
    gcongr
    exact_mod_cast hn
  exact lt_of_lt_of_le h0 h1
private theorem exp_k_13 (n : ℕ) (hn : 6 ≤ n) : ((272 : ℝ) / 100) ^ 13 < (5 * (n : ℝ)) ^ 4 := by
  have h0 : ((272 : ℝ) / 100) ^ 13 < (5 * (6 : ℝ)) ^ 4 := by norm_num
  have h1 : (5 * (6 : ℝ)) ^ 4 ≤ (5 * (n : ℝ)) ^ 4 := by
    gcongr
    exact_mod_cast hn
  exact lt_of_lt_of_le h0 h1
private theorem exp_k_14 (n : ℕ) (hn : 7 ≤ n) : ((272 : ℝ) / 100) ^ 14 < (5 * (n : ℝ)) ^ 4 := by
  have h0 : ((272 : ℝ) / 100) ^ 14 < (5 * (7 : ℝ)) ^ 4 := by norm_num
  have h1 : (5 * (7 : ℝ)) ^ 4 ≤ (5 * (n : ℝ)) ^ 4 := by
    gcongr
    exact_mod_cast hn
  exact lt_of_lt_of_le h0 h1
private theorem exp_k_15 (n : ℕ) (hn : 9 ≤ n) : ((272 : ℝ) / 100) ^ 15 < (5 * (n : ℝ)) ^ 4 := by
  have h0 : ((272 : ℝ) / 100) ^ 15 < (5 * (9 : ℝ)) ^ 4 := by norm_num
  have h1 : (5 * (9 : ℝ)) ^ 4 ≤ (5 * (n : ℝ)) ^ 4 := by
    gcongr
    exact_mod_cast hn
  exact lt_of_lt_of_le h0 h1
private theorem exp_k_16 (n : ℕ) (hn : 11 ≤ n) : ((272 : ℝ) / 100) ^ 16 < (5 * (n : ℝ)) ^ 4 := by
  have h0 : ((272 : ℝ) / 100) ^ 16 < (5 * (11 : ℝ)) ^ 4 := by norm_num
  have h1 : (5 * (11 : ℝ)) ^ 4 ≤ (5 * (n : ℝ)) ^ 4 := by
    gcongr
    exact_mod_cast hn
  exact lt_of_lt_of_le h0 h1
private theorem exp_k_17 (n : ℕ) (hn : 15 ≤ n) : ((272 : ℝ) / 100) ^ 17 < (5 * (n : ℝ)) ^ 4 := by
  have h0 : ((272 : ℝ) / 100) ^ 17 < (5 * (15 : ℝ)) ^ 4 := by norm_num
  have h1 : (5 * (15 : ℝ)) ^ 4 ≤ (5 * (n : ℝ)) ^ 4 := by
    gcongr
    exact_mod_cast hn
  exact lt_of_lt_of_le h0 h1
private theorem exp_k_18 (n : ℕ) (hn : 19 ≤ n) : ((272 : ℝ) / 100) ^ 18 < (5 * (n : ℝ)) ^ 4 := by
  have h0 : ((272 : ℝ) / 100) ^ 18 < (5 * (19 : ℝ)) ^ 4 := by norm_num
  have h1 : (5 * (19 : ℝ)) ^ 4 ≤ (5 * (n : ℝ)) ^ 4 := by
    gcongr
    exact_mod_cast hn
  exact lt_of_lt_of_le h0 h1
private theorem exp_k_19 (n : ℕ) (hn : 24 ≤ n) : ((272 : ℝ) / 100) ^ 19 < (5 * (n : ℝ)) ^ 4 := by
  have h0 : ((272 : ℝ) / 100) ^ 19 < (5 * (24 : ℝ)) ^ 4 := by norm_num
  have h1 : (5 * (24 : ℝ)) ^ 4 ≤ (5 * (n : ℝ)) ^ 4 := by
    gcongr
    exact_mod_cast hn
  exact lt_of_lt_of_le h0 h1
private theorem exp_k_20 (n : ℕ) (hn : 30 ≤ n) : ((272 : ℝ) / 100) ^ 20 < (5 * (n : ℝ)) ^ 4 := by
  have h0 : ((272 : ℝ) / 100) ^ 20 < (5 * (30 : ℝ)) ^ 4 := by norm_num
  have h1 : (5 * (30 : ℝ)) ^ 4 ≤ (5 * (n : ℝ)) ^ 4 := by
    gcongr
    exact_mod_cast hn
  exact lt_of_lt_of_le h0 h1
private theorem exp_k_21 (n : ℕ) (hn : 39 ≤ n) : ((272 : ℝ) / 100) ^ 21 < (5 * (n : ℝ)) ^ 4 := by
  have h0 : ((272 : ℝ) / 100) ^ 21 < (5 * (39 : ℝ)) ^ 4 := by norm_num
  have h1 : (5 * (39 : ℝ)) ^ 4 ≤ (5 * (n : ℝ)) ^ 4 := by
    gcongr
    exact_mod_cast hn
  exact lt_of_lt_of_le h0 h1
private theorem exp_k_22 (n : ℕ) (hn : 50 ≤ n) : ((272 : ℝ) / 100) ^ 22 < (5 * (n : ℝ)) ^ 4 := by
  have h0 : ((272 : ℝ) / 100) ^ 22 < (5 * (50 : ℝ)) ^ 4 := by norm_num
  have h1 : (5 * (50 : ℝ)) ^ 4 ≤ (5 * (n : ℝ)) ^ 4 := by
    gcongr
    exact_mod_cast hn
  exact lt_of_lt_of_le h0 h1
private theorem exp_k_23 (n : ℕ) (hn : 64 ≤ n) : ((272 : ℝ) / 100) ^ 23 < (5 * (n : ℝ)) ^ 4 := by
  have h0 : ((272 : ℝ) / 100) ^ 23 < (5 * (64 : ℝ)) ^ 4 := by norm_num
  have h1 : (5 * (64 : ℝ)) ^ 4 ≤ (5 * (n : ℝ)) ^ 4 := by
    gcongr
    exact_mod_cast hn
  exact lt_of_lt_of_le h0 h1
private theorem exp_k_24 (n : ℕ) (hn : 81 ≤ n) : ((272 : ℝ) / 100) ^ 24 < (5 * (n : ℝ)) ^ 4 := by
  have h0 : ((272 : ℝ) / 100) ^ 24 < (5 * (81 : ℝ)) ^ 4 := by norm_num
  have h1 : (5 * (81 : ℝ)) ^ 4 ≤ (5 * (n : ℝ)) ^ 4 := by
    gcongr
    exact_mod_cast hn
  exact lt_of_lt_of_le h0 h1
private theorem exp_k_25 (n : ℕ) (hn : 105 ≤ n) : ((272 : ℝ) / 100) ^ 25 < (5 * (n : ℝ)) ^ 4 := by
  have h0 : ((272 : ℝ) / 100) ^ 25 < (5 * (105 : ℝ)) ^ 4 := by norm_num
  have h1 : (5 * (105 : ℝ)) ^ 4 ≤ (5 * (n : ℝ)) ^ 4 := by
    gcongr
    exact_mod_cast hn
  exact lt_of_lt_of_le h0 h1
private theorem exp_k_26 (n : ℕ) (hn : 134 ≤ n) : ((272 : ℝ) / 100) ^ 26 < (5 * (n : ℝ)) ^ 4 := by
  have h0 : ((272 : ℝ) / 100) ^ 26 < (5 * (134 : ℝ)) ^ 4 := by norm_num
  have h1 : (5 * (134 : ℝ)) ^ 4 ≤ (5 * (n : ℝ)) ^ 4 := by
    gcongr
    exact_mod_cast hn
  exact lt_of_lt_of_le h0 h1
private theorem exp_k_27 (n : ℕ) (hn : 172 ≤ n) : ((272 : ℝ) / 100) ^ 27 < (5 * (n : ℝ)) ^ 4 := by
  have h0 : ((272 : ℝ) / 100) ^ 27 < (5 * (172 : ℝ)) ^ 4 := by norm_num
  have h1 : (5 * (172 : ℝ)) ^ 4 ≤ (5 * (n : ℝ)) ^ 4 := by
    gcongr
    exact_mod_cast hn
  exact lt_of_lt_of_le h0 h1
private theorem exp_k_28 (n : ℕ) (hn : 221 ≤ n) : ((272 : ℝ) / 100) ^ 28 < (5 * (n : ℝ)) ^ 4 := by
  have h0 : ((272 : ℝ) / 100) ^ 28 < (5 * (221 : ℝ)) ^ 4 := by norm_num
  have h1 : (5 * (221 : ℝ)) ^ 4 ≤ (5 * (n : ℝ)) ^ 4 := by
    gcongr
    exact_mod_cast hn
  exact lt_of_lt_of_le h0 h1
private theorem exp_k_29 (n : ℕ) (hn : 283 ≤ n) : ((272 : ℝ) / 100) ^ 29 < (5 * (n : ℝ)) ^ 4 := by
  have h0 : ((272 : ℝ) / 100) ^ 29 < (5 * (283 : ℝ)) ^ 4 := by norm_num
  have h1 : (5 * (283 : ℝ)) ^ 4 ≤ (5 * (n : ℝ)) ^ 4 := by
    gcongr
    exact_mod_cast hn
  exact lt_of_lt_of_le h0 h1

private theorem block_1_25 (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 25) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧ (p * n + Nat.primeCounting p).Prime := by
  if h1 : n = 1 then subst h1; exact ⟨2, prime_2, bound_of_exp 1 2 6 (by decide) (exp_k_6 1 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h2 : n = 2 then subst h2; exact ⟨2, prime_2, bound_of_exp 2 2 9 (by decide) (exp_k_9 2 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h3 : n = 3 then subst h3; exact ⟨2, prime_2, bound_of_exp 3 2 10 (by decide) (exp_k_10 3 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h4 : n = 4 then subst h4; exact ⟨5, prime_5, bound_of_exp 4 5 11 (by decide) (exp_k_11 4 (by decide)) (by decide), by rw [pi_5]; norm_num⟩ else
  if h5 : n = 5 then subst h5; exact ⟨2, prime_2, bound_of_exp 5 2 12 (by decide) (exp_k_12 5 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h6 : n = 6 then subst h6; exact ⟨2, prime_2, bound_of_exp 6 2 13 (by decide) (exp_k_13 6 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h7 : n = 7 then subst h7; exact ⟨3, prime_3, bound_of_exp 7 3 14 (by decide) (exp_k_14 7 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h8 : n = 8 then subst h8; exact ⟨2, prime_2, bound_of_exp 8 2 14 (by decide) (exp_k_14 8 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h9 : n = 9 then subst h9; exact ⟨2, prime_2, bound_of_exp 9 2 15 (by decide) (exp_k_15 9 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h10 : n = 10 then subst h10; exact ⟨5, prime_5, bound_of_exp 10 5 15 (by decide) (exp_k_15 10 (by decide)) (by decide), by rw [pi_5]; norm_num⟩ else
  if h11 : n = 11 then subst h11; exact ⟨2, prime_2, bound_of_exp 11 2 16 (by decide) (exp_k_16 11 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h12 : n = 12 then subst h12; exact ⟨11, prime_11, bound_of_exp 12 11 16 (by decide) (exp_k_16 12 (by decide)) (by decide), by rw [pi_11]; norm_num⟩ else
  if h13 : n = 13 then subst h13; exact ⟨3, prime_3, bound_of_exp 13 3 16 (by decide) (exp_k_16 13 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h14 : n = 14 then subst h14; exact ⟨2, prime_2, bound_of_exp 14 2 16 (by decide) (exp_k_16 14 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h15 : n = 15 then subst h15; exact ⟨2, prime_2, bound_of_exp 15 2 17 (by decide) (exp_k_17 15 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h16 : n = 16 then subst h16; exact ⟨5, prime_5, bound_of_exp 16 5 17 (by decide) (exp_k_17 16 (by decide)) (by decide), by rw [pi_5]; norm_num⟩ else
  if h17 : n = 17 then subst h17; exact ⟨3, prime_3, bound_of_exp 17 3 17 (by decide) (exp_k_17 17 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h18 : n = 18 then subst h18; exact ⟨2, prime_2, bound_of_exp 18 2 17 (by decide) (exp_k_17 18 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h19 : n = 19 then subst h19; exact ⟨3, prime_3, bound_of_exp 19 3 18 (by decide) (exp_k_18 19 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h20 : n = 20 then subst h20; exact ⟨2, prime_2, bound_of_exp 20 2 18 (by decide) (exp_k_18 20 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h21 : n = 21 then subst h21; exact ⟨2, prime_2, bound_of_exp 21 2 18 (by decide) (exp_k_18 21 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h22 : n = 22 then subst h22; exact ⟨5, prime_5, bound_of_exp 22 5 18 (by decide) (exp_k_18 22 (by decide)) (by decide), by rw [pi_5]; norm_num⟩ else
  if h23 : n = 23 then subst h23; exact ⟨2, prime_2, bound_of_exp 23 2 18 (by decide) (exp_k_18 23 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h24 : n = 24 then subst h24; exact ⟨11, prime_11, bound_of_exp 24 11 19 (by decide) (exp_k_19 24 (by decide)) (by decide), by rw [pi_11]; norm_num⟩ else
  if h25 : n = 25 then subst h25; exact ⟨7, prime_7, bound_of_exp 25 7 19 (by decide) (exp_k_19 25 (by decide)) (by decide), by rw [pi_7]; norm_num⟩ else
  omega

private theorem block_26_50 (n : ℕ) (hlo : 26 ≤ n) (hhi : n ≤ 50) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧ (p * n + Nat.primeCounting p).Prime := by
  if h26 : n = 26 then subst h26; exact ⟨2, prime_2, bound_of_exp 26 2 19 (by decide) (exp_k_19 26 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h27 : n = 27 then subst h27; exact ⟨3, prime_3, bound_of_exp 27 3 19 (by decide) (exp_k_19 27 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h28 : n = 28 then subst h28; exact ⟨11, prime_11, bound_of_exp 28 11 19 (by decide) (exp_k_19 28 (by decide)) (by decide), by rw [pi_11]; norm_num⟩ else
  if h29 : n = 29 then subst h29; exact ⟨2, prime_2, bound_of_exp 29 2 19 (by decide) (exp_k_19 29 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h30 : n = 30 then subst h30; exact ⟨2, prime_2, bound_of_exp 30 2 20 (by decide) (exp_k_20 30 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h31 : n = 31 then subst h31; exact ⟨13, prime_13, bound_of_exp 31 13 20 (by decide) (exp_k_20 31 (by decide)) (by decide), by rw [pi_13]; norm_num⟩ else
  if h32 : n = 32 then subst h32; exact ⟨5, prime_5, bound_of_exp 32 5 20 (by decide) (exp_k_20 32 (by decide)) (by decide), by rw [pi_5]; norm_num⟩ else
  if h33 : n = 33 then subst h33; exact ⟨2, prime_2, bound_of_exp 33 2 20 (by decide) (exp_k_20 33 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h34 : n = 34 then subst h34; exact ⟨5, prime_5, bound_of_exp 34 5 20 (by decide) (exp_k_20 34 (by decide)) (by decide), by rw [pi_5]; norm_num⟩ else
  if h35 : n = 35 then subst h35; exact ⟨2, prime_2, bound_of_exp 35 2 20 (by decide) (exp_k_20 35 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h36 : n = 36 then subst h36; exact ⟨2, prime_2, bound_of_exp 36 2 20 (by decide) (exp_k_20 36 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h37 : n = 37 then subst h37; exact ⟨3, prime_3, bound_of_exp 37 3 20 (by decide) (exp_k_20 37 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h38 : n = 38 then subst h38; exact ⟨5, prime_5, bound_of_exp 38 5 20 (by decide) (exp_k_20 38 (by decide)) (by decide), by rw [pi_5]; norm_num⟩ else
  if h39 : n = 39 then subst h39; exact ⟨2, prime_2, bound_of_exp 39 2 21 (by decide) (exp_k_21 39 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h40 : n = 40 then subst h40; exact ⟨23, prime_23, bound_of_exp 40 23 21 (by decide) (exp_k_21 40 (by decide)) (by decide), by rw [pi_23]; norm_num⟩ else
  if h41 : n = 41 then subst h41; exact ⟨2, prime_2, bound_of_exp 41 2 21 (by decide) (exp_k_21 41 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h42 : n = 42 then subst h42; exact ⟨11, prime_11, bound_of_exp 42 11 21 (by decide) (exp_k_21 42 (by decide)) (by decide), by rw [pi_11]; norm_num⟩ else
  if h43 : n = 43 then subst h43; exact ⟨3, prime_3, bound_of_exp 43 3 21 (by decide) (exp_k_21 43 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h44 : n = 44 then subst h44; exact ⟨2, prime_2, bound_of_exp 44 2 21 (by decide) (exp_k_21 44 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h45 : n = 45 then subst h45; exact ⟨3, prime_3, bound_of_exp 45 3 21 (by decide) (exp_k_21 45 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h46 : n = 46 then subst h46; exact ⟨5, prime_5, bound_of_exp 46 5 21 (by decide) (exp_k_21 46 (by decide)) (by decide), by rw [pi_5]; norm_num⟩ else
  if h47 : n = 47 then subst h47; exact ⟨13, prime_13, bound_of_exp 47 13 21 (by decide) (exp_k_21 47 (by decide)) (by decide), by rw [pi_13]; norm_num⟩ else
  if h48 : n = 48 then subst h48; exact ⟨2, prime_2, bound_of_exp 48 2 21 (by decide) (exp_k_21 48 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h49 : n = 49 then subst h49; exact ⟨3, prime_3, bound_of_exp 49 3 21 (by decide) (exp_k_21 49 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h50 : n = 50 then subst h50; exact ⟨2, prime_2, bound_of_exp 50 2 22 (by decide) (exp_k_22 50 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  omega

private theorem block_51_75 (n : ℕ) (hlo : 51 ≤ n) (hhi : n ≤ 75) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧ (p * n + Nat.primeCounting p).Prime := by
  if h51 : n = 51 then subst h51; exact ⟨2, prime_2, bound_of_exp 51 2 22 (by decide) (exp_k_22 51 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h52 : n = 52 then subst h52; exact ⟨5, prime_5, bound_of_exp 52 5 22 (by decide) (exp_k_22 52 (by decide)) (by decide), by rw [pi_5]; norm_num⟩ else
  if h53 : n = 53 then subst h53; exact ⟨2, prime_2, bound_of_exp 53 2 22 (by decide) (exp_k_22 53 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h54 : n = 54 then subst h54; exact ⟨2, prime_2, bound_of_exp 54 2 22 (by decide) (exp_k_22 54 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h55 : n = 55 then subst h55; exact ⟨3, prime_3, bound_of_exp 55 3 22 (by decide) (exp_k_22 55 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h56 : n = 56 then subst h56; exact ⟨2, prime_2, bound_of_exp 56 2 22 (by decide) (exp_k_22 56 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h57 : n = 57 then subst h57; exact ⟨3, prime_3, bound_of_exp 57 3 22 (by decide) (exp_k_22 57 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h58 : n = 58 then subst h58; exact ⟨5, prime_5, bound_of_exp 58 5 22 (by decide) (exp_k_22 58 (by decide)) (by decide), by rw [pi_5]; norm_num⟩ else
  if h59 : n = 59 then subst h59; exact ⟨3, prime_3, bound_of_exp 59 3 22 (by decide) (exp_k_22 59 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h60 : n = 60 then subst h60; exact ⟨31, prime_31, bound_of_exp 60 31 22 (by decide) (exp_k_22 60 (by decide)) (by decide), by rw [pi_31]; norm_num⟩ else
  if h61 : n = 61 then subst h61; exact ⟨7, prime_7, bound_of_exp 61 7 22 (by decide) (exp_k_22 61 (by decide)) (by decide), by rw [pi_7]; norm_num⟩ else
  if h62 : n = 62 then subst h62; exact ⟨5, prime_5, bound_of_exp 62 5 22 (by decide) (exp_k_22 62 (by decide)) (by decide), by rw [pi_5]; norm_num⟩ else
  if h63 : n = 63 then subst h63; exact ⟨2, prime_2, bound_of_exp 63 2 22 (by decide) (exp_k_22 63 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h64 : n = 64 then subst h64; exact ⟨11, prime_11, bound_of_exp 64 11 23 (by decide) (exp_k_23 64 (by decide)) (by decide), by rw [pi_11]; norm_num⟩ else
  if h65 : n = 65 then subst h65; exact ⟨2, prime_2, bound_of_exp 65 2 23 (by decide) (exp_k_23 65 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h66 : n = 66 then subst h66; exact ⟨17, prime_17, bound_of_exp 66 17 23 (by decide) (exp_k_23 66 (by decide)) (by decide), by rw [pi_17]; norm_num⟩ else
  if h67 : n = 67 then subst h67; exact ⟨13, prime_13, bound_of_exp 67 13 23 (by decide) (exp_k_23 67 (by decide)) (by decide), by rw [pi_13]; norm_num⟩ else
  if h68 : n = 68 then subst h68; exact ⟨2, prime_2, bound_of_exp 68 2 23 (by decide) (exp_k_23 68 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h69 : n = 69 then subst h69; exact ⟨2, prime_2, bound_of_exp 69 2 23 (by decide) (exp_k_23 69 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h70 : n = 70 then subst h70; exact ⟨5, prime_5, bound_of_exp 70 5 23 (by decide) (exp_k_23 70 (by decide)) (by decide), by rw [pi_5]; norm_num⟩ else
  if h71 : n = 71 then subst h71; exact ⟨13, prime_13, bound_of_exp 71 13 23 (by decide) (exp_k_23 71 (by decide)) (by decide), by rw [pi_13]; norm_num⟩ else
  if h72 : n = 72 then subst h72; exact ⟨11, prime_11, bound_of_exp 72 11 23 (by decide) (exp_k_23 72 (by decide)) (by decide), by rw [pi_11]; norm_num⟩ else
  if h73 : n = 73 then subst h73; exact ⟨37, prime_37, bound_of_exp 73 37 23 (by decide) (exp_k_23 73 (by decide)) (by decide), by rw [pi_37]; norm_num⟩ else
  if h74 : n = 74 then subst h74; exact ⟨2, prime_2, bound_of_exp 74 2 23 (by decide) (exp_k_23 74 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h75 : n = 75 then subst h75; exact ⟨2, prime_2, bound_of_exp 75 2 23 (by decide) (exp_k_23 75 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  omega

private theorem block_76_100 (n : ℕ) (hlo : 76 ≤ n) (hhi : n ≤ 100) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧ (p * n + Nat.primeCounting p).Prime := by
  if h76 : n = 76 then subst h76; exact ⟨5, prime_5, bound_of_exp 76 5 23 (by decide) (exp_k_23 76 (by decide)) (by decide), by rw [pi_5]; norm_num⟩ else
  if h77 : n = 77 then subst h77; exact ⟨3, prime_3, bound_of_exp 77 3 23 (by decide) (exp_k_23 77 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h78 : n = 78 then subst h78; exact ⟨2, prime_2, bound_of_exp 78 2 23 (by decide) (exp_k_23 78 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h79 : n = 79 then subst h79; exact ⟨3, prime_3, bound_of_exp 79 3 23 (by decide) (exp_k_23 79 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h80 : n = 80 then subst h80; exact ⟨17, prime_17, bound_of_exp 80 17 23 (by decide) (exp_k_23 80 (by decide)) (by decide), by rw [pi_17]; norm_num⟩ else
  if h81 : n = 81 then subst h81; exact ⟨2, prime_2, bound_of_exp 81 2 24 (by decide) (exp_k_24 81 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h82 : n = 82 then subst h82; exact ⟨11, prime_11, bound_of_exp 82 11 24 (by decide) (exp_k_24 82 (by decide)) (by decide), by rw [pi_11]; norm_num⟩ else
  if h83 : n = 83 then subst h83; exact ⟨2, prime_2, bound_of_exp 83 2 24 (by decide) (exp_k_24 83 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h84 : n = 84 then subst h84; exact ⟨11, prime_11, bound_of_exp 84 11 24 (by decide) (exp_k_24 84 (by decide)) (by decide), by rw [pi_11]; norm_num⟩ else
  if h85 : n = 85 then subst h85; exact ⟨3, prime_3, bound_of_exp 85 3 24 (by decide) (exp_k_24 85 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h86 : n = 86 then subst h86; exact ⟨2, prime_2, bound_of_exp 86 2 24 (by decide) (exp_k_24 86 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h87 : n = 87 then subst h87; exact ⟨3, prime_3, bound_of_exp 87 3 24 (by decide) (exp_k_24 87 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h88 : n = 88 then subst h88; exact ⟨5, prime_5, bound_of_exp 88 5 24 (by decide) (exp_k_24 88 (by decide)) (by decide), by rw [pi_5]; norm_num⟩ else
  if h89 : n = 89 then subst h89; exact ⟨2, prime_2, bound_of_exp 89 2 24 (by decide) (exp_k_24 89 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h90 : n = 90 then subst h90; exact ⟨2, prime_2, bound_of_exp 90 2 24 (by decide) (exp_k_24 90 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h91 : n = 91 then subst h91; exact ⟨7, prime_7, bound_of_exp 91 7 24 (by decide) (exp_k_24 91 (by decide)) (by decide), by rw [pi_7]; norm_num⟩ else
  if h92 : n = 92 then subst h92; exact ⟨5, prime_5, bound_of_exp 92 5 24 (by decide) (exp_k_24 92 (by decide)) (by decide), by rw [pi_5]; norm_num⟩ else
  if h93 : n = 93 then subst h93; exact ⟨3, prime_3, bound_of_exp 93 3 24 (by decide) (exp_k_24 93 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h94 : n = 94 then subst h94; exact ⟨11, prime_11, bound_of_exp 94 11 24 (by decide) (exp_k_24 94 (by decide)) (by decide), by rw [pi_11]; norm_num⟩ else
  if h95 : n = 95 then subst h95; exact ⟨2, prime_2, bound_of_exp 95 2 24 (by decide) (exp_k_24 95 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h96 : n = 96 then subst h96; exact ⟨2, prime_2, bound_of_exp 96 2 24 (by decide) (exp_k_24 96 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h97 : n = 97 then subst h97; exact ⟨3, prime_3, bound_of_exp 97 3 24 (by decide) (exp_k_24 97 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h98 : n = 98 then subst h98; exact ⟨2, prime_2, bound_of_exp 98 2 24 (by decide) (exp_k_24 98 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h99 : n = 99 then subst h99; exact ⟨2, prime_2, bound_of_exp 99 2 24 (by decide) (exp_k_24 99 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h100 : n = 100 then subst h100; exact ⟨5, prime_5, bound_of_exp 100 5 24 (by decide) (exp_k_24 100 (by decide)) (by decide), by rw [pi_5]; norm_num⟩ else
  omega

private theorem block_101_125 (n : ℕ) (hlo : 101 ≤ n) (hhi : n ≤ 125) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧ (p * n + Nat.primeCounting p).Prime := by
  if h101 : n = 101 then subst h101; exact ⟨13, prime_13, bound_of_exp 101 13 24 (by decide) (exp_k_24 101 (by decide)) (by decide), by rw [pi_13]; norm_num⟩ else
  if h102 : n = 102 then subst h102; exact ⟨17, prime_17, bound_of_exp 102 17 24 (by decide) (exp_k_24 102 (by decide)) (by decide), by rw [pi_17]; norm_num⟩ else
  if h103 : n = 103 then subst h103; exact ⟨3, prime_3, bound_of_exp 103 3 24 (by decide) (exp_k_24 103 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h104 : n = 104 then subst h104; exact ⟨5, prime_5, bound_of_exp 104 5 24 (by decide) (exp_k_24 104 (by decide)) (by decide), by rw [pi_5]; norm_num⟩ else
  if h105 : n = 105 then subst h105; exact ⟨2, prime_2, bound_of_exp 105 2 25 (by decide) (exp_k_25 105 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h106 : n = 106 then subst h106; exact ⟨11, prime_11, bound_of_exp 106 11 25 (by decide) (exp_k_25 106 (by decide)) (by decide), by rw [pi_11]; norm_num⟩ else
  if h107 : n = 107 then subst h107; exact ⟨89, prime_89, bound_of_exp 107 89 25 (by decide) (exp_k_25 107 (by decide)) (by decide), by rw [pi_89]; norm_num⟩ else
  if h108 : n = 108 then subst h108; exact ⟨11, prime_11, bound_of_exp 108 11 25 (by decide) (exp_k_25 108 (by decide)) (by decide), by rw [pi_11]; norm_num⟩ else
  if h109 : n = 109 then subst h109; exact ⟨13, prime_13, bound_of_exp 109 13 25 (by decide) (exp_k_25 109 (by decide)) (by decide), by rw [pi_13]; norm_num⟩ else
  if h110 : n = 110 then subst h110; exact ⟨17, prime_17, bound_of_exp 110 17 25 (by decide) (exp_k_25 110 (by decide)) (by decide), by rw [pi_17]; norm_num⟩ else
  if h111 : n = 111 then subst h111; exact ⟨2, prime_2, bound_of_exp 111 2 25 (by decide) (exp_k_25 111 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h112 : n = 112 then subst h112; exact ⟨5, prime_5, bound_of_exp 112 5 25 (by decide) (exp_k_25 112 (by decide)) (by decide), by rw [pi_5]; norm_num⟩ else
  if h113 : n = 113 then subst h113; exact ⟨2, prime_2, bound_of_exp 113 2 25 (by decide) (exp_k_25 113 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h114 : n = 114 then subst h114; exact ⟨2, prime_2, bound_of_exp 114 2 25 (by decide) (exp_k_25 114 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h115 : n = 115 then subst h115; exact ⟨3, prime_3, bound_of_exp 115 3 25 (by decide) (exp_k_25 115 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h116 : n = 116 then subst h116; exact ⟨2, prime_2, bound_of_exp 116 2 25 (by decide) (exp_k_25 116 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h117 : n = 117 then subst h117; exact ⟨3, prime_3, bound_of_exp 117 3 25 (by decide) (exp_k_25 117 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h118 : n = 118 then subst h118; exact ⟨5, prime_5, bound_of_exp 118 5 25 (by decide) (exp_k_25 118 (by decide)) (by decide), by rw [pi_5]; norm_num⟩ else
  if h119 : n = 119 then subst h119; exact ⟨2, prime_2, bound_of_exp 119 2 25 (by decide) (exp_k_25 119 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h120 : n = 120 then subst h120; exact ⟨2, prime_2, bound_of_exp 120 2 25 (by decide) (exp_k_25 120 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h121 : n = 121 then subst h121; exact ⟨13, prime_13, bound_of_exp 121 13 25 (by decide) (exp_k_25 121 (by decide)) (by decide), by rw [pi_13]; norm_num⟩ else
  if h122 : n = 122 then subst h122; exact ⟨5, prime_5, bound_of_exp 122 5 25 (by decide) (exp_k_25 122 (by decide)) (by decide), by rw [pi_5]; norm_num⟩ else
  if h123 : n = 123 then subst h123; exact ⟨43, prime_43, bound_of_exp 123 43 25 (by decide) (exp_k_25 123 (by decide)) (by decide), by rw [pi_43]; norm_num⟩ else
  if h124 : n = 124 then subst h124; exact ⟨23, prime_23, bound_of_exp 124 23 25 (by decide) (exp_k_25 124 (by decide)) (by decide), by rw [pi_23]; norm_num⟩ else
  if h125 : n = 125 then subst h125; exact ⟨2, prime_2, bound_of_exp 125 2 25 (by decide) (exp_k_25 125 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  omega

private theorem block_126_150 (n : ℕ) (hlo : 126 ≤ n) (hhi : n ≤ 150) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧ (p * n + Nat.primeCounting p).Prime := by
  if h126 : n = 126 then subst h126; exact ⟨31, prime_31, bound_of_exp 126 31 25 (by decide) (exp_k_25 126 (by decide)) (by decide), by rw [pi_31]; norm_num⟩ else
  if h127 : n = 127 then subst h127; exact ⟨3, prime_3, bound_of_exp 127 3 25 (by decide) (exp_k_25 127 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h128 : n = 128 then subst h128; exact ⟨2, prime_2, bound_of_exp 128 2 25 (by decide) (exp_k_25 128 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h129 : n = 129 then subst h129; exact ⟨3, prime_3, bound_of_exp 129 3 25 (by decide) (exp_k_25 129 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h130 : n = 130 then subst h130; exact ⟨5, prime_5, bound_of_exp 130 5 25 (by decide) (exp_k_25 130 (by decide)) (by decide), by rw [pi_5]; norm_num⟩ else
  if h131 : n = 131 then subst h131; exact ⟨2, prime_2, bound_of_exp 131 2 25 (by decide) (exp_k_25 131 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h132 : n = 132 then subst h132; exact ⟨17, prime_17, bound_of_exp 132 17 25 (by decide) (exp_k_25 132 (by decide)) (by decide), by rw [pi_17]; norm_num⟩ else
  if h133 : n = 133 then subst h133; exact ⟨3, prime_3, bound_of_exp 133 3 25 (by decide) (exp_k_25 133 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h134 : n = 134 then subst h134; exact ⟨2, prime_2, bound_of_exp 134 2 26 (by decide) (exp_k_26 134 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h135 : n = 135 then subst h135; exact ⟨2, prime_2, bound_of_exp 135 2 26 (by decide) (exp_k_26 135 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h136 : n = 136 then subst h136; exact ⟨5, prime_5, bound_of_exp 136 5 26 (by decide) (exp_k_26 136 (by decide)) (by decide), by rw [pi_5]; norm_num⟩ else
  if h137 : n = 137 then subst h137; exact ⟨13, prime_13, bound_of_exp 137 13 26 (by decide) (exp_k_26 137 (by decide)) (by decide), by rw [pi_13]; norm_num⟩ else
  if h138 : n = 138 then subst h138; exact ⟨2, prime_2, bound_of_exp 138 2 26 (by decide) (exp_k_26 138 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h139 : n = 139 then subst h139; exact ⟨3, prime_3, bound_of_exp 139 3 26 (by decide) (exp_k_26 139 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h140 : n = 140 then subst h140; exact ⟨2, prime_2, bound_of_exp 140 2 26 (by decide) (exp_k_26 140 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h141 : n = 141 then subst h141; exact ⟨2, prime_2, bound_of_exp 141 2 26 (by decide) (exp_k_26 141 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h142 : n = 142 then subst h142; exact ⟨11, prime_11, bound_of_exp 142 11 26 (by decide) (exp_k_26 142 (by decide)) (by decide), by rw [pi_11]; norm_num⟩ else
  if h143 : n = 143 then subst h143; exact ⟨3, prime_3, bound_of_exp 143 3 26 (by decide) (exp_k_26 143 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h144 : n = 144 then subst h144; exact ⟨59, prime_59, bound_of_exp 144 59 26 (by decide) (exp_k_26 144 (by decide)) (by decide), by rw [pi_59]; norm_num⟩ else
  if h145 : n = 145 then subst h145; exact ⟨7, prime_7, bound_of_exp 145 7 26 (by decide) (exp_k_26 145 (by decide)) (by decide), by rw [pi_7]; norm_num⟩ else
  if h146 : n = 146 then subst h146; exact ⟨2, prime_2, bound_of_exp 146 2 26 (by decide) (exp_k_26 146 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h147 : n = 147 then subst h147; exact ⟨3, prime_3, bound_of_exp 147 3 26 (by decide) (exp_k_26 147 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h148 : n = 148 then subst h148; exact ⟨5, prime_5, bound_of_exp 148 5 26 (by decide) (exp_k_26 148 (by decide)) (by decide), by rw [pi_5]; norm_num⟩ else
  if h149 : n = 149 then subst h149; exact ⟨3, prime_3, bound_of_exp 149 3 26 (by decide) (exp_k_26 149 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h150 : n = 150 then subst h150; exact ⟨17, prime_17, bound_of_exp 150 17 26 (by decide) (exp_k_26 150 (by decide)) (by decide), by rw [pi_17]; norm_num⟩ else
  omega

private theorem block_151_175 (n : ℕ) (hlo : 151 ≤ n) (hhi : n ≤ 175) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧ (p * n + Nat.primeCounting p).Prime := by
  if h151 : n = 151 then subst h151; exact ⟨7, prime_7, bound_of_exp 151 7 26 (by decide) (exp_k_26 151 (by decide)) (by decide), by rw [pi_7]; norm_num⟩ else
  if h152 : n = 152 then subst h152; exact ⟨17, prime_17, bound_of_exp 152 17 26 (by decide) (exp_k_26 152 (by decide)) (by decide), by rw [pi_17]; norm_num⟩ else
  if h153 : n = 153 then subst h153; exact ⟨2, prime_2, bound_of_exp 153 2 26 (by decide) (exp_k_26 153 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h154 : n = 154 then subst h154; exact ⟨5, prime_5, bound_of_exp 154 5 26 (by decide) (exp_k_26 154 (by decide)) (by decide), by rw [pi_5]; norm_num⟩ else
  if h155 : n = 155 then subst h155; exact ⟨2, prime_2, bound_of_exp 155 2 26 (by decide) (exp_k_26 155 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h156 : n = 156 then subst h156; exact ⟨2, prime_2, bound_of_exp 156 2 26 (by decide) (exp_k_26 156 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h157 : n = 157 then subst h157; exact ⟨7, prime_7, bound_of_exp 157 7 26 (by decide) (exp_k_26 157 (by decide)) (by decide), by rw [pi_7]; norm_num⟩ else
  if h158 : n = 158 then subst h158; exact ⟨2, prime_2, bound_of_exp 158 2 26 (by decide) (exp_k_26 158 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h159 : n = 159 then subst h159; exact ⟨3, prime_3, bound_of_exp 159 3 26 (by decide) (exp_k_26 159 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h160 : n = 160 then subst h160; exact ⟨67, prime_67, bound_of_exp 160 67 26 (by decide) (exp_k_26 160 (by decide)) (by decide), by rw [pi_67]; norm_num⟩ else
  if h161 : n = 161 then subst h161; exact ⟨13, prime_13, bound_of_exp 161 13 26 (by decide) (exp_k_26 161 (by decide)) (by decide), by rw [pi_13]; norm_num⟩ else
  if h162 : n = 162 then subst h162; exact ⟨11, prime_11, bound_of_exp 162 11 26 (by decide) (exp_k_26 162 (by decide)) (by decide), by rw [pi_11]; norm_num⟩ else
  if h163 : n = 163 then subst h163; exact ⟨3, prime_3, bound_of_exp 163 3 26 (by decide) (exp_k_26 163 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h164 : n = 164 then subst h164; exact ⟨5, prime_5, bound_of_exp 164 5 26 (by decide) (exp_k_26 164 (by decide)) (by decide), by rw [pi_5]; norm_num⟩ else
  if h165 : n = 165 then subst h165; exact ⟨2, prime_2, bound_of_exp 165 2 26 (by decide) (exp_k_26 165 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h166 : n = 166 then subst h166; exact ⟨11, prime_11, bound_of_exp 166 11 26 (by decide) (exp_k_26 166 (by decide)) (by decide), by rw [pi_11]; norm_num⟩ else
  if h167 : n = 167 then subst h167; exact ⟨3, prime_3, bound_of_exp 167 3 26 (by decide) (exp_k_26 167 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h168 : n = 168 then subst h168; exact ⟨2, prime_2, bound_of_exp 168 2 26 (by decide) (exp_k_26 168 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h169 : n = 169 then subst h169; exact ⟨3, prime_3, bound_of_exp 169 3 26 (by decide) (exp_k_26 169 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h170 : n = 170 then subst h170; exact ⟨5, prime_5, bound_of_exp 170 5 26 (by decide) (exp_k_26 170 (by decide)) (by decide), by rw [pi_5]; norm_num⟩ else
  if h171 : n = 171 then subst h171; exact ⟨7, prime_7, bound_of_exp 171 7 26 (by decide) (exp_k_26 171 (by decide)) (by decide), by rw [pi_7]; norm_num⟩ else
  if h172 : n = 172 then subst h172; exact ⟨5, prime_5, bound_of_exp 172 5 27 (by decide) (exp_k_27 172 (by decide)) (by decide), by rw [pi_5]; norm_num⟩ else
  if h173 : n = 173 then subst h173; exact ⟨2, prime_2, bound_of_exp 173 2 27 (by decide) (exp_k_27 173 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h174 : n = 174 then subst h174; exact ⟨2, prime_2, bound_of_exp 174 2 27 (by decide) (exp_k_27 174 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h175 : n = 175 then subst h175; exact ⟨7, prime_7, bound_of_exp 175 7 27 (by decide) (exp_k_27 175 (by decide)) (by decide), by rw [pi_7]; norm_num⟩ else
  omega

private theorem block_176_200 (n : ℕ) (hlo : 176 ≤ n) (hhi : n ≤ 200) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧ (p * n + Nat.primeCounting p).Prime := by
  if h176 : n = 176 then subst h176; exact ⟨2, prime_2, bound_of_exp 176 2 27 (by decide) (exp_k_27 176 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h177 : n = 177 then subst h177; exact ⟨19, prime_19, bound_of_exp 177 19 27 (by decide) (exp_k_27 177 (by decide)) (by decide), by rw [pi_19]; norm_num⟩ else
  if h178 : n = 178 then subst h178; exact ⟨83, prime_83, bound_of_exp 178 83 27 (by decide) (exp_k_27 178 (by decide)) (by decide), by rw [pi_83]; norm_num⟩ else
  if h179 : n = 179 then subst h179; exact ⟨2, prime_2, bound_of_exp 179 2 27 (by decide) (exp_k_27 179 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h180 : n = 180 then subst h180; exact ⟨17, prime_17, bound_of_exp 180 17 27 (by decide) (exp_k_27 180 (by decide)) (by decide), by rw [pi_17]; norm_num⟩ else
  if h181 : n = 181 then subst h181; exact ⟨37, prime_37, bound_of_exp 181 37 27 (by decide) (exp_k_27 181 (by decide)) (by decide), by rw [pi_37]; norm_num⟩ else
  if h182 : n = 182 then subst h182; exact ⟨31, prime_31, bound_of_exp 182 31 27 (by decide) (exp_k_27 182 (by decide)) (by decide), by rw [pi_31]; norm_num⟩ else
  if h183 : n = 183 then subst h183; exact ⟨2, prime_2, bound_of_exp 183 2 27 (by decide) (exp_k_27 183 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h184 : n = 184 then subst h184; exact ⟨11, prime_11, bound_of_exp 184 11 27 (by decide) (exp_k_27 184 (by decide)) (by decide), by rw [pi_11]; norm_num⟩ else
  if h185 : n = 185 then subst h185; exact ⟨3, prime_3, bound_of_exp 185 3 27 (by decide) (exp_k_27 185 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h186 : n = 186 then subst h186; exact ⟨2, prime_2, bound_of_exp 186 2 27 (by decide) (exp_k_27 186 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h187 : n = 187 then subst h187; exact ⟨3, prime_3, bound_of_exp 187 3 27 (by decide) (exp_k_27 187 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h188 : n = 188 then subst h188; exact ⟨17, prime_17, bound_of_exp 188 17 27 (by decide) (exp_k_27 188 (by decide)) (by decide), by rw [pi_17]; norm_num⟩ else
  if h189 : n = 189 then subst h189; exact ⟨2, prime_2, bound_of_exp 189 2 27 (by decide) (exp_k_27 189 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h190 : n = 190 then subst h190; exact ⟨5, prime_5, bound_of_exp 190 5 27 (by decide) (exp_k_27 190 (by decide)) (by decide), by rw [pi_5]; norm_num⟩ else
  if h191 : n = 191 then subst h191; exact ⟨2, prime_2, bound_of_exp 191 2 27 (by decide) (exp_k_27 191 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h192 : n = 192 then subst h192; exact ⟨17, prime_17, bound_of_exp 192 17 27 (by decide) (exp_k_27 192 (by decide)) (by decide), by rw [pi_17]; norm_num⟩ else
  if h193 : n = 193 then subst h193; exact ⟨71, prime_71, bound_of_exp 193 71 27 (by decide) (exp_k_27 193 (by decide)) (by decide), by rw [pi_71]; norm_num⟩ else
  if h194 : n = 194 then subst h194; exact ⟨2, prime_2, bound_of_exp 194 2 27 (by decide) (exp_k_27 194 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h195 : n = 195 then subst h195; exact ⟨3, prime_3, bound_of_exp 195 3 27 (by decide) (exp_k_27 195 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h196 : n = 196 then subst h196; exact ⟨5, prime_5, bound_of_exp 196 5 27 (by decide) (exp_k_27 196 (by decide)) (by decide), by rw [pi_5]; norm_num⟩ else
  if h197 : n = 197 then subst h197; exact ⟨3, prime_3, bound_of_exp 197 3 27 (by decide) (exp_k_27 197 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h198 : n = 198 then subst h198; exact ⟨2, prime_2, bound_of_exp 198 2 27 (by decide) (exp_k_27 198 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h199 : n = 199 then subst h199; exact ⟨3, prime_3, bound_of_exp 199 3 27 (by decide) (exp_k_27 199 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h200 : n = 200 then subst h200; exact ⟨2, prime_2, bound_of_exp 200 2 27 (by decide) (exp_k_27 200 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  omega

private theorem block_201_225 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 225) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧ (p * n + Nat.primeCounting p).Prime := by
  if h201 : n = 201 then subst h201; exact ⟨29, prime_29, bound_of_exp 201 29 27 (by decide) (exp_k_27 201 (by decide)) (by decide), by rw [pi_29]; norm_num⟩ else
  if h202 : n = 202 then subst h202; exact ⟨5, prime_5, bound_of_exp 202 5 27 (by decide) (exp_k_27 202 (by decide)) (by decide), by rw [pi_5]; norm_num⟩ else
  if h203 : n = 203 then subst h203; exact ⟨29, prime_29, bound_of_exp 203 29 27 (by decide) (exp_k_27 203 (by decide)) (by decide), by rw [pi_29]; norm_num⟩ else
  if h204 : n = 204 then subst h204; exact ⟨2, prime_2, bound_of_exp 204 2 27 (by decide) (exp_k_27 204 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h205 : n = 205 then subst h205; exact ⟨3, prime_3, bound_of_exp 205 3 27 (by decide) (exp_k_27 205 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h206 : n = 206 then subst h206; exact ⟨5, prime_5, bound_of_exp 206 5 27 (by decide) (exp_k_27 206 (by decide)) (by decide), by rw [pi_5]; norm_num⟩ else
  if h207 : n = 207 then subst h207; exact ⟨7, prime_7, bound_of_exp 207 7 27 (by decide) (exp_k_27 207 (by decide)) (by decide), by rw [pi_7]; norm_num⟩ else
  if h208 : n = 208 then subst h208; exact ⟨11, prime_11, bound_of_exp 208 11 27 (by decide) (exp_k_27 208 (by decide)) (by decide), by rw [pi_11]; norm_num⟩ else
  if h209 : n = 209 then subst h209; exact ⟨2, prime_2, bound_of_exp 209 2 27 (by decide) (exp_k_27 209 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h210 : n = 210 then subst h210; exact ⟨2, prime_2, bound_of_exp 210 2 27 (by decide) (exp_k_27 210 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h211 : n = 211 then subst h211; exact ⟨7, prime_7, bound_of_exp 211 7 27 (by decide) (exp_k_27 211 (by decide)) (by decide), by rw [pi_7]; norm_num⟩ else
  if h212 : n = 212 then subst h212; exact ⟨5, prime_5, bound_of_exp 212 5 27 (by decide) (exp_k_27 212 (by decide)) (by decide), by rw [pi_5]; norm_num⟩ else
  if h213 : n = 213 then subst h213; exact ⟨3, prime_3, bound_of_exp 213 3 27 (by decide) (exp_k_27 213 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h214 : n = 214 then subst h214; exact ⟨23, prime_23, bound_of_exp 214 23 27 (by decide) (exp_k_27 214 (by decide)) (by decide), by rw [pi_23]; norm_num⟩ else
  if h215 : n = 215 then subst h215; exact ⟨2, prime_2, bound_of_exp 215 2 27 (by decide) (exp_k_27 215 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h216 : n = 216 then subst h216; exact ⟨2, prime_2, bound_of_exp 216 2 27 (by decide) (exp_k_27 216 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h217 : n = 217 then subst h217; exact ⟨3, prime_3, bound_of_exp 217 3 27 (by decide) (exp_k_27 217 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h218 : n = 218 then subst h218; exact ⟨5, prime_5, bound_of_exp 218 5 27 (by decide) (exp_k_27 218 (by decide)) (by decide), by rw [pi_5]; norm_num⟩ else
  if h219 : n = 219 then subst h219; exact ⟨2, prime_2, bound_of_exp 219 2 27 (by decide) (exp_k_27 219 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h220 : n = 220 then subst h220; exact ⟨5, prime_5, bound_of_exp 220 5 27 (by decide) (exp_k_27 220 (by decide)) (by decide), by rw [pi_5]; norm_num⟩ else
  if h221 : n = 221 then subst h221; exact ⟨2, prime_2, bound_of_exp 221 2 28 (by decide) (exp_k_28 221 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h222 : n = 222 then subst h222; exact ⟨11, prime_11, bound_of_exp 222 11 28 (by decide) (exp_k_28 222 (by decide)) (by decide), by rw [pi_11]; norm_num⟩ else
  if h223 : n = 223 then subst h223; exact ⟨37, prime_37, bound_of_exp 223 37 28 (by decide) (exp_k_28 223 (by decide)) (by decide), by rw [pi_37]; norm_num⟩ else
  if h224 : n = 224 then subst h224; exact ⟨2, prime_2, bound_of_exp 224 2 28 (by decide) (exp_k_28 224 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h225 : n = 225 then subst h225; exact ⟨3, prime_3, bound_of_exp 225 3 28 (by decide) (exp_k_28 225 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  omega

private theorem block_226_250 (n : ℕ) (hlo : 226 ≤ n) (hhi : n ≤ 250) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧ (p * n + Nat.primeCounting p).Prime := by
  if h226 : n = 226 then subst h226; exact ⟨67, prime_67, bound_of_exp 226 67 28 (by decide) (exp_k_28 226 (by decide)) (by decide), by rw [pi_67]; norm_num⟩ else
  if h227 : n = 227 then subst h227; exact ⟨3, prime_3, bound_of_exp 227 3 28 (by decide) (exp_k_28 227 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h228 : n = 228 then subst h228; exact ⟨2, prime_2, bound_of_exp 228 2 28 (by decide) (exp_k_28 228 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h229 : n = 229 then subst h229; exact ⟨7, prime_7, bound_of_exp 229 7 28 (by decide) (exp_k_28 229 (by decide)) (by decide), by rw [pi_7]; norm_num⟩ else
  if h230 : n = 230 then subst h230; exact ⟨2, prime_2, bound_of_exp 230 2 28 (by decide) (exp_k_28 230 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h231 : n = 231 then subst h231; exact ⟨2, prime_2, bound_of_exp 231 2 28 (by decide) (exp_k_28 231 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h232 : n = 232 then subst h232; exact ⟨5, prime_5, bound_of_exp 232 5 28 (by decide) (exp_k_28 232 (by decide)) (by decide), by rw [pi_5]; norm_num⟩ else
  if h233 : n = 233 then subst h233; exact ⟨2, prime_2, bound_of_exp 233 2 28 (by decide) (exp_k_28 233 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h234 : n = 234 then subst h234; exact ⟨11, prime_11, bound_of_exp 234 11 28 (by decide) (exp_k_28 234 (by decide)) (by decide), by rw [pi_11]; norm_num⟩ else
  if h235 : n = 235 then subst h235; exact ⟨13, prime_13, bound_of_exp 235 13 28 (by decide) (exp_k_28 235 (by decide)) (by decide), by rw [pi_13]; norm_num⟩ else
  if h236 : n = 236 then subst h236; exact ⟨17, prime_17, bound_of_exp 236 17 28 (by decide) (exp_k_28 236 (by decide)) (by decide), by rw [pi_17]; norm_num⟩ else
  if h237 : n = 237 then subst h237; exact ⟨7, prime_7, bound_of_exp 237 7 28 (by decide) (exp_k_28 237 (by decide)) (by decide), by rw [pi_7]; norm_num⟩ else
  if h238 : n = 238 then subst h238; exact ⟨5, prime_5, bound_of_exp 238 5 28 (by decide) (exp_k_28 238 (by decide)) (by decide), by rw [pi_5]; norm_num⟩ else
  if h239 : n = 239 then subst h239; exact ⟨2, prime_2, bound_of_exp 239 2 28 (by decide) (exp_k_28 239 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h240 : n = 240 then subst h240; exact ⟨31, prime_31, bound_of_exp 240 31 28 (by decide) (exp_k_28 240 (by decide)) (by decide), by rw [pi_31]; norm_num⟩ else
  if h241 : n = 241 then subst h241; exact ⟨37, prime_37, bound_of_exp 241 37 28 (by decide) (exp_k_28 241 (by decide)) (by decide), by rw [pi_37]; norm_num⟩ else
  if h242 : n = 242 then subst h242; exact ⟨5, prime_5, bound_of_exp 242 5 28 (by decide) (exp_k_28 242 (by decide)) (by decide), by rw [pi_5]; norm_num⟩ else
  if h243 : n = 243 then subst h243; exact ⟨2, prime_2, bound_of_exp 243 2 28 (by decide) (exp_k_28 243 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h244 : n = 244 then subst h244; exact ⟨5, prime_5, bound_of_exp 244 5 28 (by decide) (exp_k_28 244 (by decide)) (by decide), by rw [pi_5]; norm_num⟩ else
  if h245 : n = 245 then subst h245; exact ⟨2, prime_2, bound_of_exp 245 2 28 (by decide) (exp_k_28 245 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h246 : n = 246 then subst h246; exact ⟨11, prime_11, bound_of_exp 246 11 28 (by decide) (exp_k_28 246 (by decide)) (by decide), by rw [pi_11]; norm_num⟩ else
  if h247 : n = 247 then subst h247; exact ⟨3, prime_3, bound_of_exp 247 3 28 (by decide) (exp_k_28 247 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h248 : n = 248 then subst h248; exact ⟨31, prime_31, bound_of_exp 248 31 28 (by decide) (exp_k_28 248 (by decide)) (by decide), by rw [pi_31]; norm_num⟩ else
  if h249 : n = 249 then subst h249; exact ⟨2, prime_2, bound_of_exp 249 2 28 (by decide) (exp_k_28 249 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h250 : n = 250 then subst h250; exact ⟨59, prime_59, bound_of_exp 250 59 28 (by decide) (exp_k_28 250 (by decide)) (by decide), by rw [pi_59]; norm_num⟩ else
  omega

private theorem block_251_275 (n : ℕ) (hlo : 251 ≤ n) (hhi : n ≤ 275) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧ (p * n + Nat.primeCounting p).Prime := by
  if h251 : n = 251 then subst h251; exact ⟨2, prime_2, bound_of_exp 251 2 28 (by decide) (exp_k_28 251 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h252 : n = 252 then subst h252; exact ⟨11, prime_11, bound_of_exp 252 11 28 (by decide) (exp_k_28 252 (by decide)) (by decide), by rw [pi_11]; norm_num⟩ else
  if h253 : n = 253 then subst h253; exact ⟨3, prime_3, bound_of_exp 253 3 28 (by decide) (exp_k_28 253 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h254 : n = 254 then subst h254; exact ⟨2, prime_2, bound_of_exp 254 2 28 (by decide) (exp_k_28 254 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h255 : n = 255 then subst h255; exact ⟨7, prime_7, bound_of_exp 255 7 28 (by decide) (exp_k_28 255 (by decide)) (by decide), by rw [pi_7]; norm_num⟩ else
  if h256 : n = 256 then subst h256; exact ⟨5, prime_5, bound_of_exp 256 5 28 (by decide) (exp_k_28 256 (by decide)) (by decide), by rw [pi_5]; norm_num⟩ else
  if h257 : n = 257 then subst h257; exact ⟨3, prime_3, bound_of_exp 257 3 28 (by decide) (exp_k_28 257 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h258 : n = 258 then subst h258; exact ⟨11, prime_11, bound_of_exp 258 11 28 (by decide) (exp_k_28 258 (by decide)) (by decide), by rw [pi_11]; norm_num⟩ else
  if h259 : n = 259 then subst h259; exact ⟨13, prime_13, bound_of_exp 259 13 28 (by decide) (exp_k_28 259 (by decide)) (by decide), by rw [pi_13]; norm_num⟩ else
  if h260 : n = 260 then subst h260; exact ⟨2, prime_2, bound_of_exp 260 2 28 (by decide) (exp_k_28 260 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h261 : n = 261 then subst h261; exact ⟨2, prime_2, bound_of_exp 261 2 28 (by decide) (exp_k_28 261 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h262 : n = 262 then subst h262; exact ⟨11, prime_11, bound_of_exp 262 11 28 (by decide) (exp_k_28 262 (by decide)) (by decide), by rw [pi_11]; norm_num⟩ else
  if h263 : n = 263 then subst h263; exact ⟨37, prime_37, bound_of_exp 263 37 28 (by decide) (exp_k_28 263 (by decide)) (by decide), by rw [pi_37]; norm_num⟩ else
  if h264 : n = 264 then subst h264; exact ⟨11, prime_11, bound_of_exp 264 11 28 (by decide) (exp_k_28 264 (by decide)) (by decide), by rw [pi_11]; norm_num⟩ else
  if h265 : n = 265 then subst h265; exact ⟨3, prime_3, bound_of_exp 265 3 28 (by decide) (exp_k_28 265 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h266 : n = 266 then subst h266; exact ⟨47, prime_47, bound_of_exp 266 47 28 (by decide) (exp_k_28 266 (by decide)) (by decide), by rw [pi_47]; norm_num⟩ else
  if h267 : n = 267 then subst h267; exact ⟨7, prime_7, bound_of_exp 267 7 28 (by decide) (exp_k_28 267 (by decide)) (by decide), by rw [pi_7]; norm_num⟩ else
  if h268 : n = 268 then subst h268; exact ⟨11, prime_11, bound_of_exp 268 11 28 (by decide) (exp_k_28 268 (by decide)) (by decide), by rw [pi_11]; norm_num⟩ else
  if h269 : n = 269 then subst h269; exact ⟨3, prime_3, bound_of_exp 269 3 28 (by decide) (exp_k_28 269 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h270 : n = 270 then subst h270; exact ⟨2, prime_2, bound_of_exp 270 2 28 (by decide) (exp_k_28 270 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h271 : n = 271 then subst h271; exact ⟨7, prime_7, bound_of_exp 271 7 28 (by decide) (exp_k_28 271 (by decide)) (by decide), by rw [pi_7]; norm_num⟩ else
  if h272 : n = 272 then subst h272; exact ⟨31, prime_31, bound_of_exp 272 31 28 (by decide) (exp_k_28 272 (by decide)) (by decide), by rw [pi_31]; norm_num⟩ else
  if h273 : n = 273 then subst h273; exact ⟨2, prime_2, bound_of_exp 273 2 28 (by decide) (exp_k_28 273 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h274 : n = 274 then subst h274; exact ⟨5, prime_5, bound_of_exp 274 5 28 (by decide) (exp_k_28 274 (by decide)) (by decide), by rw [pi_5]; norm_num⟩ else
  if h275 : n = 275 then subst h275; exact ⟨3, prime_3, bound_of_exp 275 3 28 (by decide) (exp_k_28 275 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  omega

private theorem block_276_300 (n : ℕ) (hlo : 276 ≤ n) (hhi : n ≤ 300) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) ∧ (p * n + Nat.primeCounting p).Prime := by
  if h276 : n = 276 then subst h276; exact ⟨11, prime_11, bound_of_exp 276 11 28 (by decide) (exp_k_28 276 (by decide)) (by decide), by rw [pi_11]; norm_num⟩ else
  if h277 : n = 277 then subst h277; exact ⟨13, prime_13, bound_of_exp 277 13 28 (by decide) (exp_k_28 277 (by decide)) (by decide), by rw [pi_13]; norm_num⟩ else
  if h278 : n = 278 then subst h278; exact ⟨2, prime_2, bound_of_exp 278 2 28 (by decide) (exp_k_28 278 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h279 : n = 279 then subst h279; exact ⟨3, prime_3, bound_of_exp 279 3 28 (by decide) (exp_k_28 279 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h280 : n = 280 then subst h280; exact ⟨23, prime_23, bound_of_exp 280 23 28 (by decide) (exp_k_28 280 (by decide)) (by decide), by rw [pi_23]; norm_num⟩ else
  if h281 : n = 281 then subst h281; exact ⟨2, prime_2, bound_of_exp 281 2 28 (by decide) (exp_k_28 281 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h282 : n = 282 then subst h282; exact ⟨17, prime_17, bound_of_exp 282 17 28 (by decide) (exp_k_28 282 (by decide)) (by decide), by rw [pi_17]; norm_num⟩ else
  if h283 : n = 283 then subst h283; exact ⟨71, prime_71, bound_of_exp 283 71 29 (by decide) (exp_k_29 283 (by decide)) (by decide), by rw [pi_71]; norm_num⟩ else
  if h284 : n = 284 then subst h284; exact ⟨2, prime_2, bound_of_exp 284 2 29 (by decide) (exp_k_29 284 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h285 : n = 285 then subst h285; exact ⟨2, prime_2, bound_of_exp 285 2 29 (by decide) (exp_k_29 285 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h286 : n = 286 then subst h286; exact ⟨5, prime_5, bound_of_exp 286 5 29 (by decide) (exp_k_29 286 (by decide)) (by decide), by rw [pi_5]; norm_num⟩ else
  if h287 : n = 287 then subst h287; exact ⟨3, prime_3, bound_of_exp 287 3 29 (by decide) (exp_k_29 287 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h288 : n = 288 then subst h288; exact ⟨2, prime_2, bound_of_exp 288 2 29 (by decide) (exp_k_29 288 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h289 : n = 289 then subst h289; exact ⟨7, prime_7, bound_of_exp 289 7 29 (by decide) (exp_k_29 289 (by decide)) (by decide), by rw [pi_7]; norm_num⟩ else
  if h290 : n = 290 then subst h290; exact ⟨5, prime_5, bound_of_exp 290 5 29 (by decide) (exp_k_29 290 (by decide)) (by decide), by rw [pi_5]; norm_num⟩ else
  if h291 : n = 291 then subst h291; exact ⟨43, prime_43, bound_of_exp 291 43 29 (by decide) (exp_k_29 291 (by decide)) (by decide), by rw [pi_43]; norm_num⟩ else
  if h292 : n = 292 then subst h292; exact ⟨11, prime_11, bound_of_exp 292 11 29 (by decide) (exp_k_29 292 (by decide)) (by decide), by rw [pi_11]; norm_num⟩ else
  if h293 : n = 293 then subst h293; exact ⟨2, prime_2, bound_of_exp 293 2 29 (by decide) (exp_k_29 293 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h294 : n = 294 then subst h294; exact ⟨67, prime_67, bound_of_exp 294 67 29 (by decide) (exp_k_29 294 (by decide)) (by decide), by rw [pi_67]; norm_num⟩ else
  if h295 : n = 295 then subst h295; exact ⟨3, prime_3, bound_of_exp 295 3 29 (by decide) (exp_k_29 295 (by decide)) (by decide), by rw [pi_3]; norm_num⟩ else
  if h296 : n = 296 then subst h296; exact ⟨2, prime_2, bound_of_exp 296 2 29 (by decide) (exp_k_29 296 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h297 : n = 297 then subst h297; exact ⟨7, prime_7, bound_of_exp 297 7 29 (by decide) (exp_k_29 297 (by decide)) (by decide), by rw [pi_7]; norm_num⟩ else
  if h298 : n = 298 then subst h298; exact ⟨5, prime_5, bound_of_exp 298 5 29 (by decide) (exp_k_29 298 (by decide)) (by decide), by rw [pi_5]; norm_num⟩ else
  if h299 : n = 299 then subst h299; exact ⟨2, prime_2, bound_of_exp 299 2 29 (by decide) (exp_k_29 299 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  if h300 : n = 300 then subst h300; exact ⟨2, prime_2, bound_of_exp 300 2 29 (by decide) (exp_k_29 300 (by decide)) (by decide), by rw [pi_2]; norm_num⟩ else
  omega

end OMA.P_oeis_a237453_R1_H3_R1_H1

theorem OMA.solution : OMA.R_oeis_a237453_R1_H3_R1.H1 := by
  intro n hpos hle
  by_cases h0 : n ≤ 25
  · exact OMA.P_oeis_a237453_R1_H3_R1_H1.block_1_25 n (by omega) h0
  by_cases h1 : n ≤ 50
  · exact OMA.P_oeis_a237453_R1_H3_R1_H1.block_26_50 n (by omega) h1
  by_cases h2 : n ≤ 75
  · exact OMA.P_oeis_a237453_R1_H3_R1_H1.block_51_75 n (by omega) h2
  by_cases h3 : n ≤ 100
  · exact OMA.P_oeis_a237453_R1_H3_R1_H1.block_76_100 n (by omega) h3
  by_cases h4 : n ≤ 125
  · exact OMA.P_oeis_a237453_R1_H3_R1_H1.block_101_125 n (by omega) h4
  by_cases h5 : n ≤ 150
  · exact OMA.P_oeis_a237453_R1_H3_R1_H1.block_126_150 n (by omega) h5
  by_cases h6 : n ≤ 175
  · exact OMA.P_oeis_a237453_R1_H3_R1_H1.block_151_175 n (by omega) h6
  by_cases h7 : n ≤ 200
  · exact OMA.P_oeis_a237453_R1_H3_R1_H1.block_176_200 n (by omega) h7
  by_cases h8 : n ≤ 225
  · exact OMA.P_oeis_a237453_R1_H3_R1_H1.block_201_225 n (by omega) h8
  by_cases h9 : n ≤ 250
  · exact OMA.P_oeis_a237453_R1_H3_R1_H1.block_226_250 n (by omega) h9
  by_cases h10 : n ≤ 275
  · exact OMA.P_oeis_a237453_R1_H3_R1_H1.block_251_275 n (by omega) h10
  exact OMA.P_oeis_a237453_R1_H3_R1_H1.block_276_300 n (by omega) hle
