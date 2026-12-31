import OMAReductions.R_oeis_a046232_R1_H1_R1_H2_R2
import Mathlib

open OMA.R_oeis_a046232_R1_H1_R1_H2_R2

/-
# Two disjoint reflected blocks of a base-four cube

Credit: @retiredrats
Source: https://oeis.org/A046232

Put X = 4^t, Y = 4^w. In radix X the coefficients from low to high
are 1, A, B, D, BY, AY², Y³, with A=3c, B=3(c²+Y), D=c³+6cY.
All are below X. A possible extra digit of B has to pair with a zero,
including when w=0 (when its partner is the top digit of D).
-/

namespace CubeBlocks

/-- Reflection including possible zero padding, indexed from 0 to L. -/
def Symm (n L : ℕ) : Prop :=
  ∀ i ≤ L, n / 4^i % 4 = n / 4^(L-i) % 4


def dig (n i : ℕ) := n / 4^i % 4

lemma bottom {t u i : ℕ} (v : ℕ) (h : i < t) :
    dig (u+4^t*v) i = dig u i := by
  have dvd : 4^i*4 ∣ 4^t := by rw [← pow_succ];exact pow_dvd_pow 4 h
  have a : (u+4^t*v)%(4^i*4) = u%(4^i*4) := by
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left dvd v),
      Nat.add_zero,Nat.mod_mod]
  unfold dig
  rw [← Nat.mod_mul_right_div_self,a,Nat.mod_mul_right_div_self]

lemma pop {t u : ℕ} (v i : ℕ) (h : u < 4^t) :
    dig (u+4^t*v) (t+i) = dig v i := by
  unfold dig
  rw [pow_add,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt h,zero_add]

lemma shift (v w i : ℕ) : dig (v*4^w) (w+i) = dig v i := by
  unfold dig
  rw [pow_add,← Nat.div_div_eq_div_mul,Nat.mul_div_cancel _ (by positivity)]

lemma coeff {c y : ℕ} (p : 1 ≤ y) (b : 3*c < 4*y) :
    3*(c^2+y) < 16*y^2 ∧ 4*(c^3+6*c*y) < 100*y^3 := by
  have a : c ≤ 2*y := by omega
  have a2 := Nat.pow_le_pow_left a 2
  have a3 := Nat.pow_le_pow_left a 3
  have v : y ≤ y^2 := Nat.le_self_pow (by decide) _
  have z : y^2 ≤ y^3 := Nat.pow_le_pow_right p (by decide)
  constructor
  · nlinarith
  · nlinarith [Nat.mul_le_mul_right y a]

lemma blocks {t w A B D : ℕ} (size : 100*(4^w)^3 < 4^t)
    (a : A < 4*4^w) (b : B < 16*(4^w)^2) (d : 4*D < 100*(4^w)^3)
    (pal : Symm (1+4^t*(A+4^t*(B+4^t*(D+4^t*(B*4^w+4^t*
      (A*(4^w)^2+4^t*(4^w)^3)))))) (3*(2*t+w))) :
    Symm A w ∧ Symm B (2*w) ∧ B < 4*(4^w)^2 := by
  have p : 1 ≤ 4^w := Nat.one_le_pow w 4 (by decide)
  have p2 : 4^w ≤ (4^w)^2 := Nat.le_self_pow (by decide) _
  have p3 : (4^w)^2 ≤ (4^w)^3 := Nat.pow_le_pow_right p (by decide)
  have m : 3*w+3 < t := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 4)).mp
    rw [pow_add,mul_comm 3 w,pow_mul]
    norm_num
    omega
  have t0 : 1 < 4^t := by omega
  have t1 : A < 4^t := by omega
  have t2 : B < 4^t := by omega
  have t3 : D < 4^t := by omega
  have t4 : B*4^w < 4^t := by
    nlinarith only [Nat.mul_lt_mul_of_pos_right b (show 0<4^w by positivity),size,
      Nat.zero_le ((4^w)^3)]
  let n5 := A*(4^w)^2+4^t*(4^w)^3
  let n4 := B*4^w+4^t*n5
  let n3 := D+4^t*n4
  let n2 := B+4^t*n3
  let n1 := A+4^t*n2
  let n := 1+4^t*n1
  let L := 3*(2*t+w)
  have step1 (i : ℕ) : dig n (t+i) = dig n1 i := pop _ _ t0
  have step2 (i : ℕ) : dig n (2*t+i) = dig n2 i := by
    rw [show 2*t+i = t+(t+i) by omega,step1]
    exact pop _ _ t1
  have step3 (i : ℕ) : dig n (3*t+i) = dig n3 i := by
    rw [show 3*t+i = 2*t+(t+i) by omega,step2]
    exact pop _ _ t2
  have step4 (i : ℕ) : dig n (4*t+i) = dig n4 i := by
    rw [show 4*t+i = 3*t+(t+i) by omega,step3]
    exact pop _ _ t3
  have step5 (i : ℕ) : dig n (5*t+i) = dig n5 i := by
    rw [show 5*t+i = 4*t+(t+i) by omega,step4]
    exact pop _ _ t4
  have mirror (i j : ℕ) (eq : i+j=L) : dig n i = dig n j := by
    rw [show j = L-i by omega]
    exact pal i (by unfold L at eq; omega)
  refine ⟨?_,?_,?_⟩
  · intro i le
    have u := mirror (t+i) (5*t+(2*w+(w-i))) (by unfold L;omega)
    rw [step1,step5] at u
    unfold n1 n5 at u
    rw [bottom _ (by omega),bottom _ (by omega),← pow_mul,mul_comm w 2,shift] at u
    exact u
  · intro i le
    have u := mirror (2*t+i) (4*t+(w+(2*w-i))) (by unfold L;omega)
    rw [step2,step4] at u
    unfold n2 n4 at u
    rw [bottom _ (by omega),bottom _ (by omega),shift] at u
    exact u
  · have edge : dig n (4*t+w-1) = 0 := by
      cases w with
      | zero =>
        rw [show 4*t+0-1=3*t+(t-1) by omega,step3]
        unfold n3
        rw [bottom _ (by omega)]
        have small : D < 4^(t-1) := by
          have z : 4^t = 4^(t-1)*4 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
          omega
        unfold dig
        rw [Nat.div_eq_of_lt small]
      | succ j =>
        rw [show 4*t+(j+1)-1=4*t+j by omega,step4]
        unfold n4
        rw [bottom _ (by omega)]
        unfold dig
        rw [pow_succ,mul_comm (4^j),← mul_assoc,Nat.mul_div_cancel _ (by positivity)]
        exact Nat.mul_mod_left _ _
    have u := mirror (2*t+(2*w+1)) (4*t+w-1) (by unfold L;omega)
    rw [edge,step2] at u
    unfold n2 at u
    rw [bottom _ (by omega)] at u
    unfold dig at u
    have c : 4^(2*w+1) = 4*(4^w)^2 := by
      rw [pow_succ',mul_comm 2 w,pow_mul]
    rw [c] at u
    have v : B / (4*(4^w)^2) < 4 :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
    rw [Nat.mod_eq_of_lt v] at u
    exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < 4*(4^w)^2)).mp
      (show B / (4*(4^w)^2) < 1 by omega) |>.trans_le (by simp)

end CubeBlocks

theorem OMA.solution : OMA.R_oeis_a046232_R1_H1_R1_H2_R2.H2 := by
  intro t w c size a pal
  obtain ⟨b,d⟩ := CubeBlocks.coeff (Nat.one_le_pow w 4 (by decide)) a
  change CubeBlocks.Symm ((1+c*4^t+4^w*(4^t)^2)^3) (3*(2*t+w)) at pal
  apply CubeBlocks.blocks size a b d
  convert pal using 1
  ring
