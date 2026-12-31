import OMAReductions.R_Erdos977_erdos_977_variants_stewart_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @TurtlesMaster1

-- Credit: @bigdegenenergy

/-!
The non-Wieferich case: `v ≤ 1`, and `X(p) * log d > 1` because
`p * exp (-log p / (51.9 log log p)) ≥ exp (log p / 2) ≥ 1 + 2 log 2` and `d ≥ 4`.
-/

namespace OMA.P_Erdos977_erdos_977_variants_stewart_R1_H1_R1_H1_R1_H2

/-- In `ZMod p`, `p ∣ 2^k - 1` is the same as `2^k = 1`. -/
theorem dvd_iff_pow_eq_one (p k : ℕ) :
    p ∣ 2 ^ k - 1 ↔ (2 : ZMod p) ^ k = 1 := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1]
  push_cast
  exact sub_eq_zero

/-- For an odd prime `p`, the multiplicative order of `2` in `ZMod p` is positive. -/
theorem order_pos (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) : 0 < orderOf (2 : ZMod p) := by
  have := Fact.mk hp
  have h20 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  rw [orderOf_pos_iff, isOfFinOrder_iff_pow_eq_one]
  exact ⟨p - 1, by omega, ZMod.pow_card_sub_one_eq_one h20⟩

/-- For a prime `p > 16`, the order of `2` modulo `p` is at least `4`. -/
theorem order_ge_four (p : ℕ) (hp : p.Prime) (hp16 : 16 < p) : 4 ≤ orderOf (2 : ZMod p) := by
  have hdpos := order_pos p hp (by omega)
  have hpd : p ∣ 2 ^ orderOf (2 : ZMod p) - 1 :=
    (dvd_iff_pow_eq_one p _).mpr (pow_orderOf_eq_one 2)
  by_contra h
  have hlt : 1 < 2 ^ orderOf (2 : ZMod p) := Nat.one_lt_two_pow (by omega)
  have hle : p ≤ 2 ^ orderOf (2 : ZMod p) - 1 := Nat.le_of_dvd (by omega) hpd
  have h8 : 2 ^ orderOf (2 : ZMod p) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

end OMA.P_Erdos977_erdos_977_variants_stewart_R1_H1_R1_H1_R1_H2

open Real in
theorem OMA.solution : OMA.R_Erdos977_erdos_977_variants_stewart_R1_H1_R1_H1_R1.H2 := by
  intro p hp hp16 hv
  have hd4 := OMA.P_Erdos977_erdos_977_variants_stewart_R1_H1_R1_H1_R1_H2.order_ge_four p hp hp16
  set d := orderOf (2 : ZMod p) with hd
  have hpR : (16 : ℝ) < p := by exact_mod_cast hp16
  have hp0 : (0 : ℝ) < p := by linarith
  have hlogp : 0 < log (p : ℝ) := log_pos (by linarith)
  have hlog2 := Real.log_two_gt_d9
  have hl16 : log (16 : ℝ) = 4 * log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow]
    push_cast
    ring
  have hlog16 : 4 * log 2 ≤ log (p : ℝ) := by
    rw [← hl16]
    exact log_le_log (by norm_num) hpR.le
  have hLL : 1 ≤ log (log (p : ℝ)) := by
    have h16 : exp 1 ≤ log (16 : ℝ) := by
      rw [hl16]
      have h2 := Real.exp_one_lt_d9
      linarith
    have hlx : exp 1 ≤ log (p : ℝ) := h16.trans (log_le_log (by norm_num) hpR.le)
    have := log_le_log (exp_pos 1) hlx
    rwa [log_exp] at this
  have hexp : exp (log (p : ℝ) / 2) ≤ (p : ℝ) * exp (-log p / (51.9 * log (log p))) := by
    have h1 : -log (p : ℝ) / 2 ≤ -log p / (51.9 * log (log p)) := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left hlogp.le (by norm_num) (by linarith)
    calc exp (log (p : ℝ) / 2) = exp (log (p : ℝ) + -log p / 2) := by
          congr 1
          ring
      _ = (p : ℝ) * exp (-log p / 2) := by rw [exp_add, exp_log hp0]
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr h1) hp0.le
  have hA : log (p : ℝ) / 2 + 1 ≤ exp (log p / 2) := add_one_le_exp _
  have hd4R : (4 : ℝ) ≤ d := by exact_mod_cast hd4
  have hl4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    push_cast
    ring
  have hlogd : 2 * log 2 ≤ log (d : ℝ) := by
    rw [← hl4]
    exact log_le_log (by norm_num) hd4R
  have hvR : (padicValNat p (2 ^ d - 1) : ℝ) ≤ 1 := by exact_mod_cast hv
  set E := (p : ℝ) * exp (-log p / (51.9 * log (log p))) with hE
  have hE1 : 1 + 2 * log 2 ≤ E := by linarith
  have hl2 : 0 < log (2 : ℝ) := by linarith
  have hm1 : (1 + 2 * log 2) * log 2 ≤ E * log 2 := mul_le_mul_of_nonneg_right hE1 hl2.le
  have hm2 : ((1 + 2 * log 2) * log 2) * (2 * log 2) ≤ E * log 2 * log (d : ℝ) :=
    mul_le_mul hm1 hlogd (by positivity) (by nlinarith)
  have ha2 : (0.47 : ℝ) < log 2 * log 2 := by nlinarith
  have ha3 : (0.47 : ℝ) * 0.6931471803 < log 2 * log 2 * log 2 :=
    mul_lt_mul'' ha2 hlog2 (by norm_num) (by norm_num)
  have hring : ((1 + 2 * log 2) * log 2) * (2 * log (2 : ℝ)) =
      2 * (log 2 * log 2) + 4 * (log 2 * log 2 * log 2) := by ring
  have hnum : 1 < ((1 + 2 * log 2) * log 2) * (2 * log (2 : ℝ)) := by
    rw [hring]
    norm_num at ha3
    linarith
  linarith
