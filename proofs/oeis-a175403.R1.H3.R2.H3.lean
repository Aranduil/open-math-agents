import OMAReductions.R_oeis_a175403_R1_H3_R2
import Mathlib

/-
# Exponent lifting modulo powers of two
Credit: @retiredrats
Source: https://oeis.org/A008839

The odd part of 5^(2^(m-2)) - 1 stays odd after the next
squaring and removal of one extra factor of two. This toggles
exactly the next bit and lets us set any number of high bits to zero.
-/

namespace FiveLifts

lemma order (m : ℕ) (hm : 2 ≤ m) : ∃ a : ℕ, 5^(2^(m-2)) = 1+2^m*(2*a+1) := by
  induction m,hm using Nat.le_induction with
  | base => exact ⟨0,by decide⟩
  | succ m hm ih =>
    obtain ⟨a,h⟩ := ih
    refine ⟨a+2^(m-2)*(2*a+1)^2,?_⟩
    rw [show (m+1)-2=(m-2)+1 by omega, pow_succ 2 (m-2),pow_mul,h,pow_succ 2 m]
    have e : 2^m = 2^(m-2)*4 := by
      rw [show (4:ℕ)=2^2 by decide,← pow_add,Nat.sub_add_cancel hm]
    rw [e]
    ring

lemma toggle (m u : ℕ) (hm : 2 ≤ m) :
    ∃ t : ℕ, 5^(u+2^(m-2)) = 5^u+2^m+2^(m+1)*t := by
  obtain ⟨a,h⟩ := order m hm
  have odd : 5^u%2=1 := by rw [Nat.pow_mod];simp
  have e : 5^u=2*(5^u/2)+1 := by omega
  refine ⟨5^u*a+5^u/2,?_⟩
  rw [pow_add,h,pow_succ 2 m]
  linarith only [congrArg (fun z : ℕ => z*2^m) e]

lemma half (x d : ℕ) (p : 0 < d) :
    x%(d*2) = x%d ∨ (x+d)%(d*2)=x%d := by
  have v := Nat.mod_lt x (show 0 < d*2 by omega)
  have r : x%(d*2)%d=x%d := Nat.mod_mod_of_dvd x (dvd_mul_right _ _)
  by_cases low : x%(d*2)<d
  · rw [Nat.mod_eq_of_lt low] at r
    exact .inl r
  · right
    let a := x%(d*2)-d
    have al : a<d := by unfold a;omega
    have eq : x%(d*2)=a+d := by unfold a;omega
    rw [eq,Nat.add_mod_right,Nat.mod_eq_of_lt al] at r
    rw [← Nat.mod_add_mod x (d*2) d,eq,show a+d+d=a+d*2 by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (show a<d*2 by omega),r]

lemma liftHigh (m v h : ℕ) (hm : 2 ≤ m) :
    ∃ j : ℕ, j < 2^h ∧ 5^(v+2^(m-2)*j)%2^(m+h)<2^m := by
  induction h with
  | zero =>
    refine ⟨0,by decide,?_⟩
    rw [mul_zero,add_zero,add_zero]
    exact Nat.mod_lt _ (by positivity)
  | succ h ih =>
    obtain ⟨j,lt,low⟩ := ih
    let u := v+2^(m-2)*j
    have choice := half (5^u) (2^(m+h)) (by positivity)
    rw [show m+h.succ=m+h+1 by omega,pow_succ 2 (m+h),pow_succ 2 h]
    rcases choice with a|a
    · refine ⟨j,by omega,?_⟩
      exact a.trans_lt low
    · refine ⟨j+2^h,by omega,?_⟩
      have e : v+2^(m-2)*(j+2^h) = u+2^(m+h-2) := by
        rw [mul_add,← add_assoc,← pow_add,show m-2+h=m+h-2 by omega]
      obtain ⟨t,q⟩ := toggle (m+h) u (by omega)
      rw [e,q,pow_succ 2 (m+h),Nat.add_mul_mod_self_left,a]
      exact low

end FiveLifts

theorem OMA.solution : OMA.R_oeis_a175403_R1_H3_R2.H3 := by
  intro m v hm
  exact FiveLifts.liftHigh m v 4 (by omega)
