import OMAReductions.R_mo_461569_R1_H1_R2_H2_R1_H2_R1
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-
# Two exact readings of the same block of digits

Credit: @retiredrats
Source: https://mathoverflow.net/questions/461569

If U=1+Bv and U^2+v=10^s, then U is the floor of the
square root, and U+B*U^2 is 1 modulo 10^s. The map
z ↦ 1-B*z^2 gains 2r decimal places under each iteration.
-/

namespace DecimalRoot

def nextBlock (B M z : ℕ) := (1+B*(M-z^2%M))%M

theorem residue (B M z : ℕ) (pos : 0 < M) :
    nextBlock B M z + B*z^2 ≡ 1 [MOD M] := by
  have h := (Nat.mod_modEq (1+B*(M-z^2%M)) M).add ((Nat.mod_modEq (z^2) M).symm.mul_left B)
  unfold nextBlock
  apply h.trans
  rw [add_assoc,← mul_add,Nat.sub_add_cancel (Nat.mod_lt _ pos).le]
  exact Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl _)

theorem gain (r h u : ℕ)
    (sol : u+10^(2*r)*u^2 ≡ 1 [MOD 10^h]) (j t : ℕ)
    (prec : t ≤ h) (steps : t ≤ 2*r*j) :
    u ≡ (nextBlock (10^(2*r)) (10^h))^[j] 0 [MOD 10^t] := by
  induction j generalizing t with
  | zero =>
    rw [show t=0 by omega,pow_zero]
    exact Nat.modEq_one
  | succ j ih =>
    let z := (nextBlock (10^(2*r)) (10^h))^[j] 0
    have small : t-2*r ≤ 2*r*j := by rw [mul_add,mul_one] at steps;omega
    have prior : u ≡ z [MOD 10^(t-2*r)] := ih _ (by omega) small
    have a : 10^(2*r)*u^2 ≡ 10^(2*r)*z^2 [MOD 10^t] := by
      apply ((prior.pow 2).mul_left' (10^(2*r))).of_dvd
      rw [← pow_add]
      exact pow_dvd_pow _ (by omega)
    have b := sol.trans (residue (10^(2*r)) (10^h) z (by positivity)).symm
    rw [Function.iterate_succ_apply']
    exact a.add_right_cancel (b.of_dvd (pow_dvd_pow _ prec))

theorem integerRoot (B N v : ℕ) (pos : 0 < B) (eq : (1+B*v)^2+v = N) :
    Nat.sqrt N = 1+B*v := by
  symm
  apply Nat.eq_sqrt.mpr
  have small := Nat.mul_le_mul_right v (show 1 ≤ B from pos)
  constructor <;> nlinarith

theorem both (r s v : ℕ) (hr : 0 < r) (hs : 0 < s)
    (eq : (1+10^(2*r)*v)^2+v = 10^s) :
    let h := s/2+1
    let M := 10^h
    let F := fun z : ℕ => (1+10^(2*r)*(M-z^2%M))%M
    Nat.sqrt (10^s) = F^[s/2/(2*r)+1] 0 := by
  let u := 1+10^(2*r)*v
  let h := s/2+1
  let j := s/2/(2*r)
  let F := nextBlock (10^(2*r)) (10^h)
  have root : Nat.sqrt (10^s) = u := integerRoot _ _ _ (by positivity) eq
  have sol : u+10^(2*r)*u^2 ≡ 1 [MOD 10^h] := by
    have h1 : u+10^(2*r)*u^2 = 1+10^(2*r)*10^s := by
      rw [← eq]
      unfold u
      ring
    rw [h1]
    exact ((dvd_mul_of_dvd_right (pow_dvd_pow 10 (by unfold h;omega : h ≤ s))
      (10^(2*r))).modEq_zero_nat.add_left 1).trans (by rw [add_zero])
  have steps : h ≤ 2*r*(j+1) := by
    have z := Nat.mod_add_div (s/2) (2*r)
    have t := Nat.mod_lt (s/2) (by omega : 0 < 2*r)
    unfold j h
    rw [mul_add,mul_one];omega
  have same : u%10^h = (F^[j+1] 0)%10^h := gain r h u sol (j+1) h le_rfl steps
  have small : u < 10^h := by
    rw [← root,Nat.sqrt_lt,← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by unfold h;omega)
  have other : F^[j+1] 0 < 10^h := by
    rw [Function.iterate_succ_apply']
    exact Nat.mod_lt _ (by positivity)
  rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt other] at same
  exact root.trans same

end DecimalRoot

theorem OMA.solution : OMA.R_mo_461569_R1_H1_R2_H2_R1_H2_R1.H2 := DecimalRoot.both
