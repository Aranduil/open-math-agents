import OMAReductions.R_mse_1402023_R1_H1_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Credit: @charlesbreeze (proof), @walterreade (parent reduction)
-- Credit: @ymontenegro (statement), @perturbedmuffin and @bigdegenenergy (earlier reductions)
-- Source: https://lefttosolve.com/r/166924
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mse-1402023.R1.H1.R1.H2.R1.H1.R1.lean
-- Source: https://math.stackexchange.com/questions/1402023

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

-- Evaluate σ d on n ^ k by factoring only the small base n.
private def evalSigma (n k d : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, ∑ j ∈ Finset.range (k * n.primeFactorsList.count p + 1), p ^ (j * d)

private theorem evalSigma_eq (n k d : ℕ) (hn : n ≠ 0) (hk : k ≠ 0) :
    σ d (n ^ k) = evalSigma n k d := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero _ hn),
      Nat.primeFactors_pow n hk, Nat.factorization_pow]
  simp only [evalSigma, Finsupp.smul_apply, smul_eq_mul, Nat.primeFactorsList_count_eq]

private def checkSigma (n : ℕ) : Bool :=
  let k := evalSigma n 1 0
  let m := evalSigma n 1 1
  decide (evalSigma m k 1 ≠ (2 ^ (k + 1) - 1) * evalSigma n k 1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem smallCheck : (List.range' 151 150).all checkSigma = true := by
  decide +kernel

theorem OMA.solution : OMA.R_mse_1402023_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro n p hlo hn hn0 _ _ _ he
  have hh := List.all_eq_true.mp smallCheck n (List.mem_range'_1.mpr (by omega))
  have h : ∀ d : ℕ, σ d n = evalSigma n 1 d :=
    fun d => by simpa only [pow_one] using evalSigma_eq n 1 d hn0.ne' one_ne_zero
  have hk := (sigma_pos 0 n hn0.ne').ne'
  rw [evalSigma_eq _ _ _ (sigma_pos 1 n hn0.ne').ne' hk,
      evalSigma_eq _ _ _ hn0.ne' hk, h 1, h 0] at he
  exact (of_decide_eq_true hh he).elim
