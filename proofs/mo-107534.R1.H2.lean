import OMAReductions.R_mo_107534_R1
import Mathlib
-- Step mo-107534.R1.H2: hypothesis H2 of reduction mo-107534.R1
-- Credit: @muhuuh
open Finset Real

lemma step (u : ℝ) (h : 0 < u) : log (u + 1) ≤ log u + 1 / u ∧ log u + 1 / (u + 1) ≤ log (u + 1) := by
  have p : 0 < (u + 1) / u := by positivity
  have a := log_le_sub_one_of_pos p
  have b := one_sub_inv_le_log_of_pos p
  rw [log_div (by positivity) h.ne'] at a b
  rw [inv_div] at b
  field_simp at a b
  constructor <;> field_simp <;> linarith

lemma sums (n : ℕ) (hn : 1 ≤ n) : ∑ k ∈ Icc 1 n, log k / k ≤ log n ^ 2 / 2 + (1 - 1 / (n : ℝ)) / 2 ∧ log (n + 1) + 3 / 10 ≤ ∑ k ∈ Icc 1 n, 1 / (k : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num; linarith [log_two_lt_d9]
  | succ m hm ih =>
    simp only [sum_Icc_succ_top (show 1 ≤ m + 1 by omega)]
    push_cast
    have h : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have a := step m (by linarith)
    have b := step (m + 1) (by linarith)
    refine ⟨?_, by linarith⟩
    have c := log_nonneg h
    have e : 1 / (m : ℝ) - 1 / (m + 1) = 1 / m * (1 / (m + 1)) := by field_simp; ring
    have f : 1 / (m : ℝ) ≤ 2 * (1 / (m + 1)) := by field_simp; linarith
    have g : 0 < 1 / ((m : ℝ) + 1) := by positivity
    rw [div_eq_mul_one_div (log _)]
    generalize 1 / (m : ℝ) = p, 1 / ((m : ℝ) + 1) = q at *
    linarith [mul_nonneg (sub_nonneg.2 a.2) (show 0 ≤ log (m + 1) - p / 2 by linarith), mul_nonneg (sub_nonneg.2 a.1) (show 0 ≤ log (m + 1) - log m by linarith)]

theorem OMA.solution : OMA.R_mo_107534_R1.H2 := by
  intro n hn x hx
  unfold OMA.S_mo_107534.powerSum
  simp only [sum_Icc_succ_top (show 1 ≤ n + 1 by omega)]
  obtain ⟨s, t⟩ := sums n (by omega)
  have N : (1201 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  have l6 : 6 ≤ log (n + 1) := by
    rw [le_log_iff_exp_le (by positivity)]
    have := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_three.le 6
    rw [← exp_nat_mul] at this
    norm_num at this
    linarith
  have lN : log (n + 1) ≤ (n + 1) / 10 := by
    rw [log_le_iff_le_exp (by positivity)]
    nlinarith [quadratic_le_exp_of_nonneg (show 0 ≤ ((n : ℝ) + 1) / 10 by positivity)]
  have lm : log n ≤ log (n + 1) := by gcongr; simp
  have a0 : 0 < ((n : ℝ) + 1) ^ x := by positivity
  have a1 : ((n : ℝ) + 1) ^ x * (n + 1) ≤ 1 := by
    rw [← rpow_add_one (by positivity)]
    exact rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have P1 : 1 ≤ ∑ k ∈ Icc 1 n, (k : ℝ) ^ x := by
    simpa using single_le_sum (f := λ k : ℕ ↦ (k : ℝ) ^ x) (λ _ _ ↦ by positivity) (mem_Icc.2 ⟨le_rfl, show 1 ≤ n by omega⟩)
  have RQ : ∑ k ∈ Icc 1 n, (k : ℝ) ^ x * log k ^ 2 ≤ log (n + 1) * ∑ k ∈ Icc 1 n, (k : ℝ) ^ x * log k := by
    rw [mul_sum]
    refine sum_le_sum λ k h ↦ ?_
    have i : (1 : ℝ) ≤ k ∧ (k : ℝ) ≤ n := by exact_mod_cast mem_Icc.1 h
    have a := log_nonneg i.1
    rw [sq, ← mul_assoc, mul_comm (log (n + 1))]
    gcongr <;> linarith
  have QP : ∑ k ∈ Icc 1 n, (k : ℝ) ^ x * log k ≤ (log (n + 1) / 2 - 1 / 20) * ∑ k ∈ Icc 1 n, (k : ℝ) ^ x := by
    have ln := log_nonneg (show 1 ≤ (n : ℝ) by linarith)
    have B : 0 ≤ (log (n + 1) / 2 - 1 / 20) * (∑ k ∈ Icc 1 n, 1 / (k : ℝ)) - ∑ k ∈ Icc 1 n, log k / k := by
      have := one_div_nonneg.2 (n.cast_nonneg (α := ℝ))
      nlinarith
    generalize log (n + 1) / 2 - 1 / 20 = c at *
    have := mul_nonneg (exp_pos ((x + 1) * c)).le B
    rw [mul_sum, ← sum_sub_distrib, mul_sum] at this
    rw [← sub_nonneg, mul_sum, ← sum_sub_distrib]
    refine this.trans (sum_le_sum λ k h ↦ ?_)
    have p : (0 : ℝ) < k := by exact_mod_cast (show 0 < k from (mem_Icc.1 h).1)
    rw [show (k : ℝ) ^ x = exp ((x + 1) * log k) / k by rw [mul_comm, ← rpow_def_of_pos p, rpow_add_one p.ne']; field_simp]
    have : 0 ≤ (exp ((x + 1) * c) - exp ((x + 1) * log k)) * (log k - c) := by
      rw [mul_nonneg_iff]
      simp only [sub_nonneg, sub_nonpos, exp_le_exp]
      rcases le_total c (log k) with h | h
      · exact .inl ⟨by nlinarith, h⟩
      · exact .inr ⟨by nlinarith, h⟩
    field_simp
    linarith
  generalize ∑ k ∈ Icc 1 n, (k : ℝ) ^ x = P, ∑ k ∈ Icc 1 n, (k : ℝ) ^ x * log k = Q, ∑ k ∈ Icc 1 n, (k : ℝ) ^ x * log k ^ 2 = R, ((n : ℝ) + 1) ^ x = a, log (n + 1) = l at *
  have P0 : 0 < P := by linarith
  have al : a*l ≤ 1/10 := by nlinarith
  have k : 0 ≤ l*P^2-Q*(2*P+a) := by
    nlinarith [mul_le_mul_of_nonneg_right al P0.le,
      mul_le_mul_of_nonneg_right QP (show 0 ≤ 2*P+a by positivity)]
  have z : 0 ≤ l*P-Q := by nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_nonneg a0.le (add_nonneg (mul_nonneg z k)
    (mul_nonneg (show 0 ≤ P*(P+a) by positivity) (sub_nonneg.2 RQ)))]
