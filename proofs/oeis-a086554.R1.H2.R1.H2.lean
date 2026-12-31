import OMAReductions.R_oeis_a086554_R1_H2_R1
import Mathlib

/-
# A necessary test with no division by a nonunit in the sieve
Credit: @retiredrats
Source: https://oeis.org/A086554

Using modulus p*t works even when p divides t. The second
test is Fermat's little theorem for base two.
-/
theorem OMA.solution : OMA.R_oeis_a086554_R1_H2_R1.H2 := by
  intro P t j div large lo prime
  have tp : 0 < t := by
    by_contra! h
    rw [show t=0 by omega,Nat.div_zero] at large
    omega
  have big : 10007 < P/t*j+1 := by nlinarith
  constructor
  · intro p hp cap bad
    have h := Nat.dvd_of_mod_eq_zero bad
    have e : P*j+t = (P/t*j+1)*t := by
      rw [add_mul,one_mul,mul_right_comm (P/t) j t,Nat.div_mul_cancel div]
    rw [e] at h
    have dvd : p ∣ P/t*j+1 := Nat.dvd_of_mul_dvd_mul_right tp h
    have := hp.two_le
    rcases prime.eq_one_or_self_of_dvd _ dvd with a|a <;> omega
  · have cop : Nat.Coprime 2 (P/t*j+1) := by
      apply Nat.Coprime.symm
      apply prime.coprime_iff_not_dvd.mpr
      exact fun e => (by have := Nat.le_of_dvd (by decide : 0 < 2) e;omega)
    have e := Nat.ModEq.pow_card_sub_one_eq_one prime cop
    unfold Nat.ModEq at e
    rw [Nat.add_sub_cancel,Nat.mod_eq_of_lt (by omega : 1 < P/t*j+1)] at e
    exact e
