import OMAStatements.S_oeis_a336633
import Mathlib.Tactic.Ring

namespace Ascent
open OMA.S_oeis_a336633 Finset PowerSeries
noncomputable section

-- The outgoing contributions have indices k and k+1. Shift one sum
-- by a single place and use the zero outside the triangular support.
lemma outside (n k : ℕ) (h : n<k) : table n k = 0 := by
  induction n generalizing k with
  | zero => simp [table,show k≠0 by omega]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [table,ih _ (by omega),ih _ (by omega)];simp

lemma advance {B : Type*} [AddCommMonoid B] (n : ℕ) (g : ℕ → B) :
    (∑ k ∈ range (n+1), table n k • ((n+2+k) • g k + (2*n+2-k) • g (k+1))) =
      ∑ k ∈ range (n+2), table (n+1) k • g k := by
  let u k := (table n k*(n+2+k)) • g k
  have h := sum_range_succ' u (n+1)
  rw [sum_range_succ,show u (n+1)=0 by simp [u,outside n _ (Nat.lt_succ_self n)],add_zero] at h
  simp only [smul_add,←mul_smul,sum_add_distrib]
  rw [show (∑ k ∈ range (n+1), (table n k*(n+2+k)) • g k) = _ from h,
    sum_range_succ' (fun k => table (n+1) k • g k)]
  simp only [u,table,add_smul,sum_add_distrib,Nat.add_zero,
    show ∀ k : ℕ, n+2+(k+1)=n+3+k by intro;omega,Nat.mul_comm]
  rw [add_right_comm]

def monomial {A : Type*} [CommSemiring A] (t x : A) (n k : ℕ) :=
  (1+x)^(n+2+k)*(1+t*x)^(2*n+2-k)*t^k

section
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  (D : Derivation R A A) (t x : A) (ht : D t=0) (hx : D x=f t x)

include ht hx in
lemma product_step (p q k : ℕ) :
    D ((1+x)^(p+1)*(1+t*x)^(q+1)*t^k)=
      ((p+1 : ℕ) : A)*((1+x)^(p+2)*(1+t*x)^(q+3)*t^k)+
      ((q+1 : ℕ) : A)*((1+x)^(p+3)*(1+t*x)^(q+2)*t^(k+1)) := by
  simp only [Derivation.leibniz,Derivation.leibniz_pow,map_add,Derivation.map_one_eq_zero,
    ht,hx,zero_add,smul_zero,add_zero,Nat.add_sub_cancel,nsmul_eq_mul,smul_eq_mul,
    mul_zero,f,Nat.cast_add,Nat.cast_one]
  simp only [pow_succ]
  ring

include ht hx in
lemma monomial_step (n k : ℕ) (hk : k ≤ n) :
    D (monomial t x n k)=
      (n+2+k) • monomial t x (n+1) k+
      (2*n+2-k) • monomial t x (n+1) (k+1) := by
  have h := product_step D t x ht hx (n+1+k) (2*n+1-k) k
  rw [show n+1+k+1=n+2+k by omega,
    show 2*n+1-k+1=2*n+2-k by omega,
    show n+1+k+2=(n+1)+2+k by omega,
    show 2*n+1-k+3=2*(n+1)+2-k by omega,
    show n+1+k+3=(n+1)+2+(k+1) by omega,
    show 2*n+1-k+2=2*(n+1)+2-(k+1) by omega] at h
  simpa only [monomial,nsmul_eq_mul] using h

def stateSum (n : ℕ) := ∑ k ∈ range (n+1), table n k • monomial t x n k

include ht hx in
lemma differential_count (n : ℕ) : D^[n] (f t x)=stateSum t x n := by
  induction n with
  | zero => simp [stateSum,table,monomial,f]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    unfold stateSum
    rw [map_sum,←advance]
    refine sum_congr rfl fun k hk => ?_
    rw [map_nsmul,monomial_step D t x ht hx n k (Nat.le_of_lt_succ (mem_range.mp hk))]

end

def rate : S := f (C t) X


lemma rate_constant : constantCoeff rate=1 := by simp [rate,f]

lemma rate_inverse : rate*reciprocal=1 := mul_invOfUnit _ _ rate_constant

lemma primitive_zero : constantCoeff H=0 := rfl

lemma primitive_one : coeff 1 H=1 := by
  rw [H,coeff_mk]
  change Polynomial.C (((1 : ℕ) : ℚ)⁻¹)*coeff 0 reciprocal=1
  rw [coeff_zero_eq_constantCoeff_apply]
  simp [reciprocal,constantCoeff_invOfUnit]

lemma cancel_nat (n : ℕ) (hn : n≠0) : Polynomial.C ((n : ℚ)⁻¹)*(n : R)=1 := by
  have h : (n : R)=Polynomial.C (n : ℚ) := by simp
  rw [h,← map_mul,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn),map_one]

lemma primitive_derivative : derivative R H=reciprocal := by
  apply PowerSeries.ext
  intro n
  rw [coeff_derivative,H,coeff_mk]
  change Polynomial.C (((n+1 : ℕ) : ℚ)⁻¹)*coeff n reciprocal*((n:R)+1)=_
  rw [← Nat.cast_add_one,mul_right_comm,cancel_nat _ (by omega),one_mul]

def flow : S := H.substInvOfIsUnit (primitive_one ▸ isUnit_one)

lemma flow_zero : constantCoeff flow=0 := constantCoeff_substInvOfIsUnit ..
lemma flow_subst : HasSubst flow := HasSubst.substInvOfIsUnit ..

lemma right_inverse : H.subst flow=X :=
  subst_substInvOfIsUnit_right _ primitive_zero _

lemma left_inverse : flow.subst H=X :=
  subst_substInvOfIsUnit_left _ primitive_zero _

lemma subst_rate : rate.subst flow=f (C t) flow := by
  have one : (1 : S).subst flow=1 := by
    rw [show (1:S)=C (1:R) from (map_one _).symm,subst_C,map_one]
    simp
  simp only [rate,f,subst_mul flow_subst,subst_add flow_subst,subst_pow flow_subst,
    subst_X flow_subst,subst_C,one]
  rfl

lemma flow_derivative : derivative R flow=f (C t) flow := by
  have h := congrArg (derivative R) right_inverse
  rw [derivative_subst flow_subst,primitive_derivative,derivative_X] at h
  have e := congrArg (substAlgHom (R := R) (S := R) flow_subst) rate_inverse
  rw [map_mul,map_one] at e
  simp only [coe_substAlgHom] at e
  rw [← subst_rate]
  calc
    _ = (rate.subst flow*reciprocal.subst flow)*(derivative R flow) := by rw [e,one_mul]
    _ = rate.subst flow := by rw [mul_assoc,h,mul_one]

lemma eval_state {B : Type*} [CommRing B] (g : B →+* R) (u x : B)
    (hu : g u=t) (hx : g x=0) (n : ℕ) :
    g (stateSum u x n)=row n := by
  simp only [stateSum,map_sum,map_nsmul,monomial,map_mul,map_pow,map_add,map_one,hu,hx,
    mul_zero,add_zero,one_pow,one_mul,row,nsmul_eq_mul,map_natCast]

lemma flow_factorial (n : ℕ) : ((n+1).factorial : R)*coeff (n+1) flow=row n := by
  have e : (derivative R)^[n+1] flow=stateSum (C t) flow n := by
    rw [Function.iterate_succ_apply,flow_derivative]
    exact @differential_count R S _ _ MvPowerSeries.instAlgebra (derivative R) (C t) flow derivative_C flow_derivative n
  have h := congrArg (constantCoeff (R := R)) e
  rw [constantCoeff_iterate_derivative,eval_state _ _ _ (by simp) flow_zero] at h
  exact h

lemma egf_eq_flow : A=flow := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    rw [A,coeff_mk,coeff_zero_eq_constantCoeff_apply]
    exact flow_zero.symm
  | succ n =>
    rw [A,coeff_mk]
    change Polynomial.C ((((n+1).factorial : ℕ) : ℚ)⁻¹)*row n=_
    rw [← flow_factorial,← mul_assoc,cancel_nat _ (Nat.factorial_ne_zero _),one_mul]

end
end Ascent

open Ascent OMA.S_oeis_a336633 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a336633.main := by
  rw [egf_eq_flow]
  refine ⟨flow_derivative,rate_inverse,primitive_derivative,right_inverse,left_inverse,?_⟩
  intro n
  have e := differential_count D (Polynomial.C t) Polynomial.X
    (by simp [D,Derivation.smul_apply]) (by simp [D,Derivation.smul_apply]) n
  rw [e]
  exact eval_state (Polynomial.evalRingHom 0) _ _ (by simp) (by simp) n
