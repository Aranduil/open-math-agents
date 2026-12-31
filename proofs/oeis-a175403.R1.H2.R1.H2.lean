import OMAReductions.R_oeis_a175403_R1_H2_R1
import Mathlib

/-
# Lifting the period of powers of three
Credit: @retiredrats
Source: https://oeis.org/A030700
-/

namespace TernaryPeriod

lemma linear (M a j : ℕ) : (1+M*a)^j ≡ 1+M*a*j [MOD M^2] := by
  induction j with
  | zero => rw [pow_zero,mul_zero,add_zero]
  | succ j ih =>
    rw [pow_succ]
    refine (ih.mul_right (1+M*a)).trans ?_
    rw [show (1+M*a*j)*(1+M*a)=1+M*a*(j+1)+M^2*(a*a*j) by ring]
    exact Nat.add_mul_mod_self_left _ _ _

lemma bound (t : ℕ) : 1+10^(t+4)<10^(t+5) := by
  have pos : 0 < 10^(t+4) := by positivity
  rw [show t+5=t+4+1 by omega,pow_succ 10 (t+4)]
  omega

lemma period (t : ℕ) : 3^(500*10^t) ≡ 1+10^(t+4) [MOD 10^(t+5)] := by
  induction t with
  | zero => unfold Nat.ModEq;decide +kernel
  | succ t ih =>
    let x := 3^(500*10^t)
    let z := x/10^(t+5)
    have r : x%10^(t+5) = 1+10^(t+4) := by
      unfold Nat.ModEq at ih
      exact ih.trans (Nat.mod_eq_of_lt (bound t))
    have eq : x = 1+10^(t+4)*(1+10*z) := by
      have h := Nat.mod_add_div x (10^(t+5))
      change x%(10^(t+5))+10^(t+5)*z=x at h
      rw [r,show t+5=t+4+1 by omega,pow_succ 10 (t+4)] at h
      rw [← h]
      ring
    rw [pow_succ 10 t,← mul_assoc, pow_mul]
    change x^10 ≡ 1+10^(t+1+4) [MOD 10^(t+1+5)]
    rw [eq]
    have d : 10^(t+1+5) ∣ (10^(t+4))^2 := by
      rw [← pow_mul]
      exact pow_dvd_pow 10 (by omega)
    refine ((linear _ _ 10).of_dvd d).trans ?_
    have scale : 10^(t+1+4) = 10^(t+4)*10 := by rw [show t+1+4=t+4+1 by omega,pow_succ 10 (t+4)]
    have lift : 10^(t+1+5) = 10^(t+4)*10*10 := by
      rw [show t+1+5=t+1+4+1 by omega,pow_succ,scale]
    rw [show 1+10^(t+4)*(1+10*z)*10=1+10^(t+1+4)+10^(t+1+5)*z by
      rw [scale,lift];ring]
    exact Nat.add_mul_mod_self_left _ _ _

end TernaryPeriod

theorem OMA.solution : OMA.R_oeis_a175403_R1_H2_R1.H2 := by
  intro t r j M
  have d : 10^(t+5) ∣ (10^(t+4))^2 := by
    rw [← pow_mul]
    exact pow_dvd_pow 10 (by omega)
  have h := ((TernaryPeriod.period t).pow j).trans
    (by simpa only [mul_one] using (TernaryPeriod.linear (10^(t+4)) 1 j).of_dvd d :
      (1+10^(t+4))^j ≡ 1+10^(t+4)*j [MOD 10^(t+5)])
  have p := h.mul_left (3^r)
  rw [← pow_mul,← pow_add,show 3^r*(1+10^(t+4)*j)=3^r+10^(t+4)*(j*3^r) by ring,
    show t+5=t+4+1 by omega,pow_succ 10 (t+4)] at p
  exact p
