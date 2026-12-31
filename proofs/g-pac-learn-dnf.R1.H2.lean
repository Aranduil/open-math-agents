import OMAReductions.R_g_pac_learn_dnf_R1
import Mathlib

-- Credit: @Qwert-ly

/-!
# Proof of g-pac-learn-dnf.R1.H2

Elementary exponential bound for Occam's razor:
for positive naturals `a, b` and `m ≥ a * (k + b)`,
`(2 : ℝ)^k * (1 - 1 / (a : ℝ))^m ≤ 1 / (b : ℝ)`.
-/

namespace OMA.P_g_pac_learn_dnf_R1_H2

theorem main : OMA.R_g_pac_learn_dnf_R1.H2 := by
  intro a b k m ha hb hm
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp ha)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hb)
  have h1a : (0 : ℝ) ≤ 1 - 1 / (a : ℝ) := by
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hdiv : 1 / (a : ℝ) ≤ 1 := (div_le_one ha_pos).mpr ha1
    linarith
  have hexp1 : 1 - 1 / (a : ℝ) ≤ Real.exp (-(1 / (a : ℝ))) := by
    have h := Real.add_one_le_exp (-(1 / (a : ℝ)))
    linarith
  have hpow : (1 - 1 / (a : ℝ)) ^ m ≤ Real.exp (-(1 / (a : ℝ))) ^ m :=
    pow_le_pow_left₀ h1a hexp1 m
  have hexp_pow : Real.exp (-(1 / (a : ℝ))) ^ m = Real.exp (-(m : ℝ) / (a : ℝ)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hm_real : (a : ℝ) * ((k : ℝ) + (b : ℝ)) ≤ (m : ℝ) := by exact_mod_cast hm
  have hdiv_le : (k : ℝ) + (b : ℝ) ≤ (m : ℝ) / (a : ℝ) := by
    rw [le_div_iff₀ ha_pos]
    linarith
  have hmono : Real.exp (-(m : ℝ) / (a : ℝ)) ≤ Real.exp (-((k : ℝ) + (b : ℝ))) :=
    Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
  have h2e : (2 : ℝ) ^ k * Real.exp (-(k : ℝ)) ≤ 1 := by
    have h2le : (2 : ℝ) ≤ Real.exp 1 := by
      have h := Real.add_one_le_exp (1 : ℝ)
      linarith
    have hmul : (2 : ℝ) * Real.exp (-1 : ℝ) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos 1)]
      exact h2le
    have hnonneg : (0 : ℝ) ≤ (2 : ℝ) * Real.exp (-1 : ℝ) := by positivity
    have hkp := pow_le_one₀ hnonneg hmul (n := k)
    rw [mul_pow, ← Real.exp_nat_mul] at hkp
    simpa [mul_neg, mul_one] using hkp
  have hbe : Real.exp (-(b : ℝ)) ≤ 1 / (b : ℝ) := by
    have h1 : (b : ℝ) ≤ Real.exp (b : ℝ) := by
      have h := Real.add_one_le_exp (b : ℝ)
      linarith
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hb_pos h1
  have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
  calc
    (2 : ℝ) ^ k * (1 - 1 / (a : ℝ)) ^ m
        ≤ (2 : ℝ) ^ k * Real.exp (-(1 / (a : ℝ))) ^ m :=
          mul_le_mul_of_nonneg_left hpow h2pos
    _ = (2 : ℝ) ^ k * Real.exp (-(m : ℝ) / (a : ℝ)) := by rw [hexp_pow]
    _ ≤ (2 : ℝ) ^ k * Real.exp (-((k : ℝ) + (b : ℝ))) :=
          mul_le_mul_of_nonneg_left hmono h2pos
    _ = ((2 : ℝ) ^ k * Real.exp (-(k : ℝ))) * Real.exp (-(b : ℝ)) := by
          rw [neg_add, Real.exp_add, mul_assoc]
    _ ≤ 1 * (1 / (b : ℝ)) :=
          mul_le_mul h2e hbe (Real.exp_pos _).le zero_le_one
    _ = 1 / (b : ℝ) := one_mul _

end OMA.P_g_pac_learn_dnf_R1_H2

theorem OMA.solution : OMA.R_g_pac_learn_dnf_R1.H2 :=
  OMA.P_g_pac_learn_dnf_R1_H2.main
