import OMAReductions.R_oeis_a175403_R1_H1_R1
import Mathlib

/-
# Base ten suffixes of powers of two
Credit: @retiredrats
Source: https://oeis.org/A007377
-/
theorem OMA.solution : OMA.R_oeis_a175403_R1_H1_R1.H2 := by
  intro w e pos big
  have r : 2^e%10^w = 2^w*(2^(e-w)%5^w) := by
    have eq : 2^e = 2^w*2^(e-w) := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
    rw [eq,show 10^w = 2^w*5^w by rw [← mul_pow];rfl,Nat.mul_mod_mul_left]
  have mod : 10^(w-1)*10 = 10^w := by rw [← pow_succ,Nat.sub_add_cancel pos]
  rw [← Nat.mod_mul_right_div_self,mod,r,Nat.div_eq_zero_iff,
    or_iff_right (Nat.pow_pos (by decide : 0 < 10)).ne']
  rw [← Nat.mul_lt_mul_left (by decide : 0 < 10), mul_comm 10 (10^(w-1)), mod,
    show 10^w = 2^w*5^w by rw [← mul_pow];rfl,
    mul_left_comm 10 (2^w), Nat.mul_lt_mul_left (by positivity : 0 < 2^w)]
