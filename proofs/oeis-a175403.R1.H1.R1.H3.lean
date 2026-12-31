import OMAReductions.R_oeis_a175403_R1_H1_R1
import Mathlib

/-
# Two digits at a time in base five
Credit: @retiredrats
Source: https://oeis.org/A007377

The multiplier 2^(4*5^(m-1)) is 1+5^m*a with a congruent to 3 mod 5.
Modulo 5^(m+2) all terms above first order drop out, since m≥2.
Multiplication by a unit modulo 25 permutes all 25 values.
-/
namespace BinaryLifts

lemma linear (M a j : ℕ) : (1+M*a)^j ≡ 1+M*a*j [MOD M^2] := by
  induction j with
  | zero => rw [pow_zero,mul_zero,add_zero]
  | succ j ih =>
    rw [pow_succ]
    refine (ih.mul_right (1+M*a)).trans ?_
    rw [show (1+M*a*j)*(1+M*a)=1+M*a*(j+1)+M^2*(a*a*j) by ring]
    exact Nat.add_mul_mod_self_left _ _ _

lemma shift (m : ℕ) (big : 2 ≤ m) :
    ∃ z : ℕ, 2^(4*5^(m-1))=1+5^m*(3+5*z) := by
  induction m,big using Nat.le_induction with
  | base => exact ⟨8388,by decide⟩
  | succ m big ih =>
    obtain ⟨z,eq⟩ := ih
    let a := 3+5*z
    refine ⟨z+5^(m-2)*(10*a^2+10*5^m*a^3+5*(5^m)^2*a^4+(5^m)^3*a^5),?_⟩
    rw [show m+1-1=m-1+1 by omega,pow_succ 5 (m-1),← mul_assoc,pow_mul,eq,pow_succ 5 m]
    have r : 5^m = 25*5^(m-2) := by
      rw [show (25:ℕ)=5^2 by decide,← pow_add,Nat.add_sub_of_le big]
    rw [r]
    unfold a
    ring

lemma solve (u c a : ℕ) (cu : u.Coprime 25) (lt : a < 25) :
    ∃ j : ℕ, j < 25 ∧ (c+u*j)%25=a := by
  obtain ⟨v,_,eq⟩ := Nat.exists_mul_mod_eq_one_of_coprime cu (by decide)
  let b := a+25-c%25
  refine ⟨v*b%25,Nat.mod_lt _ (by decide),?_⟩
  have t : u*(v*b%25)%25=b%25 := by
    rw [Nat.mul_mod_mod,← mul_assoc,Nat.mul_mod (u*v),eq,one_mul,Nat.mod_mod]
  rw [Nat.add_mod c,t,← Nat.add_mod]
  unfold b
  omega

theorem onto (m v a : ℕ) (hm : 2 ≤ m) (lt : a < 25) :
    ∃ j : ℕ, j < 25 ∧ 2^(v+4*5^(m-1)*j)%5^(m+2)/5^m=a := by
  obtain ⟨z,e⟩ := shift m hm
  have other : (3+5*z).Coprime 5 := by
    exact ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr (by omega)).symm
  have cop : (2^v*(3+5*z)).Coprime 25 :=
    ((show Nat.Coprime 2 25 by decide).pow_left v).mul_left (other.pow_right 2)
  obtain ⟨j,jb,correct⟩ := solve _ (2^v/5^m) a cop lt
  refine ⟨j,jb,?_⟩
  have dvd : 5^(m+2) ∣ (5^m)^2 := by
    rw [← pow_mul]
    exact pow_dvd_pow 5 (by omega)
  have h : 2^(v+4*5^(m-1)*j) ≡ 2^v+5^m*(2^v*(3+5*z)*j) [MOD 5^(m+2)] := by
    rw [pow_add 2 v,pow_mul 2 (4*5^(m-1)),e]
    refine ((((linear (5^m) (3+5*z) j).of_dvd dvd).mul_left (2^v))).trans ?_
    rw [show 2^v*(1+5^m*(3+5*z)*j) = 2^v+5^m*(2^v*(3+5*z)*j) by ring]
  unfold Nat.ModEq at h
  rw [h,show 5^(m+2)=5^m*25 by rw [pow_add];rfl,Nat.mod_mul_right_div_self,
    Nat.add_mul_div_left _ _ (by positivity : 0 < 5^m)]
  exact correct

end BinaryLifts

theorem OMA.solution : OMA.R_oeis_a175403_R1_H1_R1.H3 := BinaryLifts.onto
