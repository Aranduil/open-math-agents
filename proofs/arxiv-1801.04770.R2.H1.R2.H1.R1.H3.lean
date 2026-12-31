import OMAReductions.R_arxiv_1801_04770_R2_H1_R2_H1_R1
import Mathlib

/-!
# Two binomial approximations at reciprocal quadratic units

The index is 10r+1 and the seed need not be a power. For the small
root s of the reciprocal quadratic, t s^r approximates (1+s)^(-1/5)
with error at most s^(10r+1). Neighboring numerator degrees and a common
denominator degree give two independent pairs by Vandermonde convolution.
Integral coefficients after clearing a single power of five allow the
quadratic norm to force exact equality in both pairs. Their determinant
is a nonzero monomial, a contradiction.

The whole-coefficient and reciprocal-pair lemmas come from the earlier
proof for the ramified trace. The approximation here uses only one index.
-/

-- Credit: @Antimony67
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/396238

noncomputable section
namespace TwoLogs
open Set Real

namespace FifthApprox

open Polynomial Finset

def Whole (x : ℝ) : Prop := ∃ z : ℤ, x=z
def IntegralCoeffs (p : ℝ[X]) : Prop := ∀ i : ℕ, Whole (p.coeff i)

lemma Whole.zero : Whole 0 := ⟨0,by simp⟩
lemma Whole.one : Whole 1 := ⟨1,by simp⟩
lemma Whole.nat (n : ℕ) : Whole n := ⟨n,by simp⟩
lemma Whole.int (n : ℤ) : Whole n := ⟨n,rfl⟩

lemma Whole.add {x y : ℝ} (h : Whole x) (g : Whole y) : Whole (x+y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := g
  exact ⟨a+b,by simp⟩

lemma Whole.mul {x y : ℝ} (h : Whole x) (g : Whole y) : Whole (x*y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := g
  exact ⟨a*b,by simp⟩

lemma Whole.sub {x y : ℝ} (h : Whole x) (g : Whole y) : Whole (x-y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := g
  exact ⟨a-b,by simp⟩

lemma Whole.total {ι : Type*} {f : ι → ℝ} {s : Finset ι}
    (h : ∀ i ∈ s, Whole (f i)) : Whole (∑ i ∈ s, f i) := by
  classical
  unfold Whole at *
  choose! z hz using h
  exact ⟨∑ i ∈ s, z i,by rw [Int.cast_sum];exact sum_congr rfl hz⟩

lemma Whole.small {x : ℝ} (h : Whole x) (hs : |x|<1) : x=0 := by
  obtain ⟨a,rfl⟩ := h
  have hh : |a|<1 := by exact_mod_cast hs
  have := abs_lt.mp hh
  simp [show a=0 by omega]

lemma IntegralCoeffs.leading {p : ℝ[X]} (hp : IntegralCoeffs p) (hn : p≠0) :
    1≤|p.leadingCoeff| := by
  by_contra! h
  exact (leadingCoeff_ne_zero.mpr hn) ((hp _).small h)

lemma IntegralCoeffs.constant {a : ℝ} (ha : Whole a) : IntegralCoeffs (C a) := by
  intro i
  rw [coeff_C]
  split_ifs
  · exact ha
  exact Whole.zero

lemma IntegralCoeffs.variableX : IntegralCoeffs X := by
  intro i
  rw [coeff_X]
  split_ifs
  · exact Whole.one
  exact Whole.zero

lemma IntegralCoeffs.unity : IntegralCoeffs 1 := by
  simpa using IntegralCoeffs.constant Whole.one

lemma IntegralCoeffs.add {p q : ℝ[X]} (hp : IntegralCoeffs p) (hq : IntegralCoeffs q) :
    IntegralCoeffs (p+q) := by
  intro i
  rw [coeff_add]
  exact (hp i).add (hq i)

lemma IntegralCoeffs.sub {p q : ℝ[X]} (hp : IntegralCoeffs p) (hq : IntegralCoeffs q) :
    IntegralCoeffs (p-q) := by
  intro i
  rw [coeff_sub]
  exact (hp i).sub (hq i)

lemma IntegralCoeffs.mul {p q : ℝ[X]} (hp : IntegralCoeffs p) (hq : IntegralCoeffs q) :
    IntegralCoeffs (p*q) := by
  intro i
  rw [coeff_mul]
  exact Whole.total fun ij _ => (hp ij.1).mul (hq ij.2)

lemma IntegralCoeffs.pow {p : ℝ[X]} (hp : IntegralCoeffs p) (n : ℕ) :
    IntegralCoeffs (p^n) := by
  induction n with
  | zero => rw [pow_zero];exact IntegralCoeffs.unity
  | succ n ih => rw [pow_succ];exact ih.mul hp

lemma IntegralCoeffs.diff {p : ℝ[X]} (hp : IntegralCoeffs p) :
    IntegralCoeffs (derivative p) := by
  intro i
  rw [coeff_derivative]
  exact (hp (i+1)).mul ((Whole.nat i).add Whole.one)

lemma IntegralCoeffs.total {ι : Type*} {p : ι → ℝ[X]} {s : Finset ι}
    (h : ∀ i ∈ s, IntegralCoeffs (p i)) : IntegralCoeffs (∑ i ∈ s, p i) := by
  intro j
  rw [finsetSum_coeff]
  exact Whole.total fun i hi => h i hi j

end FifthApprox

namespace FifthApprox

open Polynomial Finset

/-- An elementary descent for a quadratic unit s strictly between 0 and 1. -/
lemma independent {s T : ℝ} {c : ℤ} (hs : 0<s) (h₁ : s<1)
    (ht : s*T=1) (hc : s+T=c) (b a : ℤ) (he : (a:ℝ)+b*s=0) : b=0 := by
  suffices aux : ∀ n : ℕ, ∀ b a : ℤ, b.natAbs=n → (a:ℝ)+b*s=0 → b=0 from
    aux _ b a rfl he
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro b a hb he
    by_contra hne
    have hbp : 0 < |(b:ℝ)| := abs_pos.mpr (by exact_mod_cast hne)
    have hap : |(a:ℝ)| < |(b:ℝ)| := by
      rw [show (a:ℝ)= -(b*s) by linarith only [he],abs_neg,abs_mul,abs_of_pos hs]
      exact mul_lt_of_lt_one_right hbp h₁
    have hna : (-a).natAbs<n := by
      rw [Int.natAbs_neg,← hb]
      have ht' : (a.natAbs:ℝ)<(b.natAbs:ℝ) := by simpa using hap
      exact_mod_cast ht'
    have ha : -a=0 := ih _ hna (-a) (a*c+b) rfl (by
      push_cast
      linear_combination T*he-a*hc-b*ht)
    have ha' : a=0 := neg_eq_zero.mp ha
    rw [ha',Int.cast_zero,zero_add] at he
    exact hne (by exact_mod_cast (mul_eq_zero.mp he).resolve_right hs.ne')

def Paired (s T x y : ℝ) : Prop :=
  ∃ a b : ℤ, x=(a:ℝ)+b*s ∧ y=(a:ℝ)+b*T

lemma Paired.scalar {s T x : ℝ} (h : Whole x) : Paired s T x x := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨a,0,by simp,by simp⟩

lemma Paired.sum_pair {s T x y u v : ℝ} (h : Paired s T x y) (g : Paired s T u v) :
    Paired s T (x+u) (y+v) := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  obtain ⟨c,d,rfl,rfl⟩ := g
  exact ⟨a+c,b+d,by push_cast;ring,by push_cast;ring⟩

lemma Paired.shift {s T x y : ℝ} {c : ℤ} (h : Paired s T x y)
    (ht : s*T=1) (hc : s+T=c) : Paired s T (x*s) (y*T) := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  refine ⟨-b,a+b*c,?_,?_⟩
  · push_cast
    linear_combination b*s*hc-b*ht
  push_cast
  linear_combination b*T*hc-b*ht

lemma Paired.mono {s T x : ℝ} {c : ℤ} (h : Whole x)
    (ht : s*T=1) (hc : s+T=c) (n : ℕ) : Paired s T (x*s^n) (x*T^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero,mul_one];exact Paired.scalar h
  | succ n ih => rw [pow_succ,pow_succ,← mul_assoc,← mul_assoc];exact ih.shift ht hc

lemma Paired.eval {s T : ℝ} {c : ℤ} (ht : s*T=1) (hc : s+T=c)
    {f : ℝ[X]} (hf : IntegralCoeffs f) : Paired s T (f.eval s) (f.eval T) := by
  rw [eval_eq_sum_range,eval_eq_sum_range]
  generalize range (f.natDegree+1)=S
  induction S using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty];exact Paired.scalar Whole.zero
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (Paired.mono (hf i) ht hc i).sum_pair ih

lemma exact_at_large {s T : ℝ} {c : ℤ} (hs : 0<s) (h₁ : s<1)
    (ht : s*T=1) (hc : s+T=c) {f : ℝ[X]} (hf : IntegralCoeffs f)
    (he : |f.eval s| * |f.eval T| < 1) : f.eval T=0 := by
  obtain ⟨a,b,ha,hb⟩ := Paired.eval ht hc hf
  have hw : Whole (f.eval s*f.eval T) := by
    refine ⟨a^2+a*b*c+b^2,?_⟩
    rw [ha,hb]
    push_cast
    linear_combination a*b*hc+b^2*ht
  rw [← abs_mul] at he
  rcases mul_eq_zero.mp (hw.small he) with heq|heq
  · have hz := independent hs h₁ ht hc b a (ha.symm.trans heq)
    rw [hz,Int.cast_zero,zero_mul,add_zero] at ha hb
    exact hb.trans (ha.symm.trans heq)
  exact heq

end FifthApprox

namespace FifthApprox

open Finset Polynomial

def mass (f : ℝ[X]) : ℝ := f.sum (fun _ x => |x|)

lemma mass_range (f : ℝ[X]) {n : ℕ} (hn : f.natDegree<n) :
    mass f=∑ i ∈ range n, |f.coeff i| :=
  f.sum_over_range' (f:=fun _ x => |x|) (fun _ => abs_zero) n hn

lemma mass_basic (f : ℝ[X]) : 0 ≤ mass f := by
  rw [mass_range _ (Nat.lt_succ_self _)]
  exact sum_nonneg fun i _ => abs_nonneg _

lemma mass_coeff (f : ℝ[X]) (i : ℕ) : |f.coeff i| ≤ mass f := by
  rw [mass_range _ (by omega : f.natDegree<f.natDegree+i+1)]
  exact single_le_sum (f:=fun j => |f.coeff j|) (fun _ _ => abs_nonneg _) (mem_range.mpr (by omega))

lemma mass_zero : mass 0=0 := by simp [mass]

lemma mass_const (x : ℝ) : mass (C x)=|x| := by
  rw [mass_range _ (by simp : (C x).natDegree<1)]
  simp

lemma mass_one : mass 1=1 := by simpa using mass_const 1

lemma mass_add (f g : ℝ[X]) : mass (f+g) ≤ mass f+mass g := by
  let n := max f.natDegree g.natDegree+1
  have hf : f.natDegree<n := by unfold n;omega
  have hg : g.natDegree<n := by unfold n;omega
  have hfg : (f+g).natDegree<n := by have := natDegree_add_le f g;unfold n;omega
  rw [mass_range _ hfg,mass_range _ hf,mass_range _ hg,← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [coeff_add];apply abs_add_le

lemma mass_neg (f : ℝ[X]) : mass (-f)=mass f := by
  rw [mass_range _ (Nat.lt_succ_self _),natDegree_neg,mass_range f (Nat.lt_succ_self _)]
  simp

lemma mass_sub (f g : ℝ[X]) : mass (f-g) ≤ mass f+mass g := by
  simpa only [sub_eq_add_neg,mass_neg] using mass_add f (-g)

lemma mass_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ[X]) :
    mass (∑ i ∈ s, F i) ≤ ∑ i ∈ s, mass (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mass_zero]
  | @insert i s h ih =>
    rw [sum_insert h,sum_insert h]
    exact (mass_add _ _).trans (add_le_add le_rfl ih)

lemma mass_shift (f : ℝ[X]) : mass (X*f)=mass f := by
  have h : (X*f).natDegree<f.natDegree+1+1 := by
    have h := natDegree_mul_le (p:=(X:ℝ[X])) (q:=f)
    rw [natDegree_X] at h
    omega
  rw [mass_range _ h,Finset.sum_range_succ',mass_range f (Nat.lt_succ_self _)]
  simp [coeff_X_mul]

lemma mass_X_pow_mul (f : ℝ[X]) (n : ℕ) : mass (X^n*f)=mass f := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',mul_assoc,mass_shift,ih]

lemma mass_X_pow (n : ℕ) : mass (X^n)=1 := by
  simpa only [mul_one,mass_one] using mass_X_pow_mul 1 n

lemma mass_scale (c : ℝ) (f : ℝ[X]) : mass (C c*f)=|c| * mass f := by
  have h : (C c*f).natDegree<f.natDegree+1 := by
    have h := natDegree_mul_le (p:=C c) (q:=f)
    rw [natDegree_C] at h
    omega
  rw [mass_range _ h,mass_range f (Nat.lt_succ_self _),mul_sum]
  simp only [coeff_C_mul,abs_mul]

lemma mass_mul (f g : ℝ[X]) : mass (f*g) ≤ mass f*mass g := by
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow,Finset.sum_mul]
  rw [mass_range f (Nat.lt_succ_self _),Finset.sum_mul]
  apply (mass_sum _ _).trans
  exact le_of_eq (sum_congr rfl fun i _ => by rw [mul_assoc,mass_scale,mass_X_pow_mul])

lemma mass_pow (f : ℝ[X]) (i : ℕ) : mass (f^i) ≤ mass f^i := by
  induction i with
  | zero => simp [mass_one]
  | succ i ih =>
    rw [pow_succ,pow_succ]
    exact (mass_mul _ _).trans (mul_le_mul_of_nonneg_right ih (mass_basic f))

lemma mass_deriv {f : ℝ[X]} {n : ℕ} (hn : f.natDegree<n) :
    mass (derivative f)≤n*mass f := by
  rw [derivative_apply,f.sum_over_range' (by intro i;simp) _ hn,mass_range f hn,mul_sum]
  apply (mass_sum _ _).trans
  refine sum_le_sum fun i hi => ?_
  rw [mass_scale,mass_X_pow,mul_one,abs_mul,abs_of_nonneg (Nat.cast_nonneg i : (0:ℝ) ≤ i),mul_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_range.mp hi).le) (abs_nonneg _)

lemma mass_eval {z : ℝ} (hz : 0≤z) (hz' : z≤1) (p : ℝ[X]) :
    |p.eval z| ≤ mass p := by
  rw [eval_eq_sum_range,mass_range p (Nat.lt_succ_self _)]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul,abs_of_nonneg (pow_nonneg hz i)]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hz hz')

lemma mass_big {z : ℝ} (hz : 1≤z) (p : ℝ[X]) {k : ℕ} (hk : p.natDegree≤k) :
    |p.eval z| ≤ mass p*z^k := by
  rw [eval_eq_sum_range,mass_range p (Nat.lt_succ_self _),Finset.sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i hi => ?_
  rw [abs_mul,abs_of_nonneg (pow_nonneg (by linarith : 0≤z) i)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (by have := mem_range.mp hi;omega))
    (abs_nonneg _)

lemma mass_tail {z : ℝ} (hz : 0≤z) (hz' : z≤1) {p : ℝ[X]} {k : ℕ}
    (hk : X^k ∣ p) : |p.eval z| ≤ mass p*z^k := by
  obtain ⟨g,rfl⟩ := hk
  rw [mass_X_pow_mul,eval_mul,eval_pow,eval_X,abs_mul,abs_of_nonneg (pow_nonneg hz k),mul_comm]
  exact mul_le_mul_of_nonneg_right (mass_eval hz hz' g) (pow_nonneg hz k)

lemma mass_root {T : ℝ} (hT : 1≤T) (f : ℝ[X]) :
    (T-1)*mass f ≤ mass ((X-C T)*f) := by
  have h := mass_sub (X*f) ((X-C T)*f)
  rw [show X*f-(X-C T)*f=C T*f by ring,mass_scale,abs_of_pos (by linarith : 0<T),
    mass_shift] at h
  linarith only [h]

lemma mass_high_root {T : ℝ} (hT : 1≤T) (f : ℝ[X]) {r : ℕ} (hd : (X-C T)^r ∣ f) :
    (T-1)^r*|f.leadingCoeff| ≤ mass f := by
  obtain ⟨g,rfl⟩ := hd
  have hm : ((X-C T)^r*g).leadingCoeff=g.leadingCoeff := by
    rw [leadingCoeff_mul,((monic_X_sub_C T).pow r).leadingCoeff,one_mul]
  rw [hm]
  clear hm
  induction r with
  | zero => rw [pow_zero,pow_zero,one_mul,one_mul];exact mass_coeff g _
  | succ r ih =>
    rw [pow_succ',pow_succ',mul_assoc,mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (by linarith : 0≤T-1)).trans (mass_root hT _)

end FifthApprox

namespace Ramified

open Polynomial Polynomial.Chebyshev

lemma choose_inverse {Y B : ℝ} (hY : 2≤Y) (hB : B<Y) :
    ∃ z : ℝ, 0<z ∧ B*z<1 ∧ 2*Y*z=1+z^2 := by
  let c := Real.sqrt (Y^2-1)
  have hc : 0≤c := Real.sqrt_nonneg _
  have hs : c^2=Y^2-1 := Real.sq_sqrt (by nlinarith)
  have hh : (Y+c)*(Y-c)=1 := by nlinarith only [hs]
  have hz : 0<Y-c := pos_of_mul_pos_right (by rw [hh];norm_num : 0<(Y+c)*(Y-c)) (by linarith)
  exact ⟨Y-c,hz,(mul_lt_mul_of_pos_right (show B<Y+c by linarith) hz).trans_eq hh,
    by nlinarith only [hs]⟩

/-- No field extension is needed. All normalized trace identities use
z² - 2Yz + 1 = 0 and the integer Chebyshev recurrence. -/
lemma normalized_trace (Y : ℤ) (z : ℝ) (h : 2*(Y:ℝ)*z=1+z^2) (n : ℕ) :
    2*(((T ℤ (n:ℤ)).eval Y:ℤ):ℝ)*z^n=1+z^(2*n) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one => norm_num;exact h
  | more n h₀ h₁ =>
    rw [show ((n+2:ℕ):ℤ)=(n:ℤ)+2 by norm_num,T_add_two,eval_sub,eval_mul,
      eval_mul,eval_ofNat,eval_X,← show ((n+1:ℕ):ℤ)=(n:ℤ)+1 by norm_num]
    rw [show 2*(n+1)=2*n+2 by omega,pow_add z (2*n) 2] at h₁
    rw [show 2*(n+2)=2*n+4 by omega,pow_add z (2*n)]
    rw [Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_ofNat]
    rw [pow_add z n 2]
    rw [pow_succ z n] at h₁
    linear_combination 2*(Y:ℝ)*z*h₁-z^2*h₀+(1+z^(2*n)*z^2)*h

lemma normalized_odd {x n p t j i : ℕ} {z : ℝ}
    (hn : n=2*i+1) (hz : 0<z) (he : 2*(((x:ℤ)-1:ℤ):ℝ)*z=1+z^2)
    (hv : (T ℤ (n:ℤ)).eval ((x:ℤ)-1)+1=(x:ℤ)*((p:ℤ)^(2*j)*t^10)) :
    (p:ℝ)^j*(t:ℝ)^5*z^i*(1+z)=1+z^n := by
  have ht := normalized_trace _ _ he n
  have hxx : 2*(x:ℝ)*z=(1+z)^2 := by
    push_cast at he
    linear_combination he
  have hh : 2*(((T ℤ (n:ℤ)).eval ((x:ℤ)-1)+1:ℤ):ℝ)*z^n=(1+z^n)^2 := by
    rw [show 2*n=n+n by omega,pow_add] at ht
    push_cast
    linear_combination ht
  rw [hv] at hh
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_natCast] at hh
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  have hp : z^n=(z^i)^2*z := by rw [hn,mul_comm 2 i,pow_succ,pow_mul]
  rw [hp] at hh ⊢
  rw [show 2*j=j*2 by omega,pow_mul] at hh
  linear_combination hh-((p:ℝ)^j)^2*(t:ℝ)^10*(z^i)^2*hxx

end Ramified

/-! ## A denominator for rational binomial coefficients

The coefficient at c/q^l has denominator dividing q^(l*n+v_q(n!)).
The proof is an adaptation of the fifth-denominator argument.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/396238
-- Credit: @Antimony67

namespace TracePade

open Finset Polynomial

lemma descending_product (a : ℝ) (n : ℕ) :
    (∏ i ∈ range n, (a-(i:ℝ)))=n.factorial*Ring.choose a n := by
  rw [← nsmul_eq_mul,← Ring.descPochhammer_eq_factorial_smul_choose]
  induction n with
  | zero => simp
  | succ k ih => simp [prod_range_succ,descPochhammer_succ_right,smeval_mul,smeval_natCast,ih]

lemma scaled_product (c : ℤ) (d n : ℕ) (hd : 0<d) :
    ((∏ i ∈ range n, (c-(d:ℤ)*i):ℤ):ℝ)=(d:ℝ)^n*n.factorial*Ring.choose ((c:ℝ)/d) n := by
  rw [mul_assoc,← descending_product,Int.cast_prod]
  rw [show (d:ℝ)^n=∏ _i ∈ range n, (d:ℝ) by simp,← prod_mul_distrib]
  refine prod_congr rfl ?_
  intro i _
  push_cast
  field_simp

lemma integral_product (r : ℤ) (d n : ℕ) (hd : 0<d) :
    (∏ i ∈ range n, (d*r-(d:ℤ)*i))=(d:ℤ)^n*n.factorial*Ring.choose r n := by
  apply (Int.cast_injective (α:=ℝ))
  rw [scaled_product _ _ _ hd,Int.cast_mul,Int.cast_natCast,
    show (d:ℝ)*r/d=r by field_simp]
  have h : ((Ring.choose r n:ℤ):ℝ)=Ring.choose (r:ℝ) n :=
    Ring.map_choose (Int.castRingHom ℝ) r n
  push_cast
  rw [h]

lemma prime_to_den (c : ℤ) (d n L : ℕ) (hd : 0<d) (hL : Nat.Coprime d L)
    (hl : L ∣ n.factorial) : (L:ℤ) ∣ ∏ i ∈ range n, (c-(d:ℤ)*i) := by
  obtain ⟨u,v,h⟩ := (show IsCoprime (d:ℤ) L from hL.isCoprime)
  have hm : c ≡ d*(u*c) [ZMOD (L:ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-v*c,by linear_combination c*h⟩
  have hc (j : ℕ) : (∏ i ∈ range j, (c-(d:ℤ)*i)) ≡
      (∏ i ∈ range j, (d*(u*c)-(d:ℤ)*i)) [ZMOD (L:ℤ)] := by
    induction j with
    | zero => exact Int.ModEq.refl _
    | succ j ih =>
      rw [prod_range_succ,prod_range_succ]
      exact ih.mul (hm.sub (Int.ModEq.refl _))
  have hd' : (L:ℤ) ∣ ∏ i ∈ range n, (d*(u*c)-(d:ℤ)*i) := by
    rw [integral_product _ _ _ hd]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by exact_mod_cast hl : (L:ℤ) ∣ n.factorial) _) _
  have hh := dvd_sub hd' (Int.modEq_iff_dvd.mp (hc n))
  rwa [sub_sub_cancel] at hh

lemma clear_choose (c : ℤ) {q l n a : ℕ} (hp : q.Prime) (h : n≤a) :
    ∃ k : ℤ, (q:ℝ)^(l*a+a/(q-1))*Ring.choose ((c:ℝ)/(q:ℝ)^l) n=k := by
  let e := n.factorial.factorization q
  let L := n.factorial / q^e
  have hco : Nat.Coprime (q^l) L := (Nat.coprime_ordCompl hp (Nat.factorial_ne_zero n)).pow_left l
  have hfac : q^e*L=n.factorial := Nat.ordProj_mul_ordCompl_eq_self _ _
  have hL : 0<L := Nat.ordCompl_pos q (Nat.factorial_ne_zero n)
  have hd : 0<q^l := pow_pos hp.pos _
  obtain ⟨k,hk⟩ := prime_to_den c _ n L hd hco (by rw [←hfac];exact dvd_mul_left _ _)
  have ht : (q:ℝ)^(l*n+e)*Ring.choose ((c:ℝ)/(q:ℝ)^l) n=k := by
    have hh := scaled_product c _ n hd
    rw [hk,Int.cast_mul,Int.cast_natCast,← hfac,Nat.cast_mul] at hh
    simp only [Nat.cast_pow] at hh
    apply mul_left_cancel₀ (by positivity : (L:ℝ)≠0)
    rw [pow_add,pow_mul]
    linear_combination -hh
  have he : e≤n/(q-1) := Nat.factorization_factorial_le_div_pred hp n
  have hm := Nat.add_le_add (Nat.mul_le_mul_left l h) (he.trans (Nat.div_le_div_right h))
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hm
  refine ⟨k*q^b,?_⟩
  rw [hb,pow_add,mul_right_comm,ht,Int.cast_mul,Int.cast_pow,Int.cast_natCast]

lemma choose_rec (x : ℝ) (n : ℕ) :
    ((n:ℝ)+1)*Ring.choose x (n+1)=(x-n)*Ring.choose x n := by
  apply mul_left_cancel₀ (by positivity : (n.factorial:ℝ)≠0)
  have hn := descending_product x (n+1)
  rw [prod_range_succ,descending_product,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,
    Nat.cast_one] at hn
  linear_combination -hn

lemma choose_ne (x : ℝ) (h : ∀ j : ℕ, x≠(j:ℝ)) (n : ℕ) : Ring.choose x n≠0 := by
  intro he
  have hz := descending_product x n
  rw [he,mul_zero] at hz
  exact (prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (h i)) hz

end TracePade

namespace TracePade

open Finset

lemma vandermonde (x y : ℝ) (n : ℕ) : Ring.choose (x+y) n=
    ∑ j ∈ range (n+1), Ring.choose x j*Ring.choose y (n-j) := by
  rw [Ring.add_choose_eq n (Commute.all x y),Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

lemma weighted_inner {x y : ℝ} {a : ℕ} (h : x+y=a) (n k : ℕ) (hk : k≤a) (hkn : k≤n) :
    (∑ j ∈ range (n+1), Ring.choose x j*(Ring.choose y (n-j)*(n-j).choose k))=
    Ring.choose y k*((a-k).choose (n-k):ℝ) := by
  have h₁ : x+(y-k)=((a-k:ℕ):ℝ) := by rw [Nat.cast_sub hk,← h];ring
  rw [← Ring.choose_natCast,← h₁,vandermonde,mul_sum]
  rw [← sum_subset (s₁:=range (n-k+1)) (s₂:=range (n+1)) (range_mono (by omega))]
  · refine sum_congr rfl ?_
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hh := Ring.choose_smul_choose y (by omega : k≤n-j)
    rw [nsmul_eq_mul,show n-j-k=n-k-j by omega] at hh
    rw [mul_comm (Ring.choose y (n-j)),hh];ring
  intro j hj hj'
  have hjn := Finset.mem_range.mp hj
  have hh := mt Finset.mem_range.mpr hj'
  rw [Nat.choose_eq_zero_of_lt (by omega : n-j<k),Nat.cast_zero,mul_zero,mul_zero]

lemma collapse_weight {a b n k : ℕ} (hk : k≤a) (hkn : k≤n) (hn : n≤a+b) :
    ((a+b-n).choose (a-k))*((a-k).choose (n-k))=
      (a+b-n).choose b*b.choose (n-k) := by
  by_cases h : n≤a
  · rw [Nat.choose_symm_of_eq_add (show a-k=n-k+(a-n) by omega),
      Nat.choose_mul (by omega : a-n≤a-k),
      Nat.choose_symm_of_eq_add (show a+b-n=a-n+b by omega),
      show a+b-n-(a-n)=b by omega,show a-k-(a-n)=n-k by omega]
  rw [Nat.choose_eq_zero_of_lt (by omega : a-k<n-k),
     Nat.choose_eq_zero_of_lt (by omega : a+b-n<b),mul_zero,zero_mul]

lemma outer_sum {x y : ℝ} {a b n k : ℕ} (h : x+y=a) (hn : n≤a+b) (hk : k≤a) :
    (∑ j ∈ range (n+1), Ring.choose x j *
      (Ring.choose y (n-j)*(n-j).choose k) * ((a+b-n).choose (a-k):ℝ))=
    if k≤n then ((a+b-n).choose b:ℝ)*(Ring.choose y k*(b.choose (n-k):ℝ)) else 0 := by
  split_ifs with hkn
  · rw [← Finset.sum_mul,weighted_inner h n k hk hkn]
    have hh := congrArg (fun z : ℕ => (z:ℝ)) (collapse_weight (b:=b) hk hkn hn)
    simp only [Nat.cast_mul] at hh
    linear_combination Ring.choose y k*hh
  refine sum_eq_zero fun j _ => ?_
  rw [Nat.choose_eq_zero_of_lt (by omega : n-j<k),Nat.cast_zero,mul_zero,mul_zero,zero_mul]

lemma upper_range (f : ℕ → ℝ) {a n : ℕ} (hn : n≤a) :
    (∑ k ∈ range (a+1), if k≤n then f k else 0)=∑ k ∈ range (n+1), f k := by
  rw [← sum_subset (s₁:=range (n+1)) (s₂:=range (a+1)) (range_mono (by omega))]
  · exact sum_congr rfl fun i hi => if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  intro i _ hi
  exact if_neg (by have := mt Finset.mem_range.mpr hi;omega)

/-- Coefficients up to and including a+b in the product of the
right Padé denominator and the binomial power series. -/
lemma contact_sum (a b n : ℕ) (hn : n≤a+b) (δ : ℝ) :
    (∑ j ∈ range (n+1), Ring.choose (a+δ) j*((a+b-j).choose a:ℝ)*
      Ring.choose (-δ) (n-j))=Ring.choose ((b:ℝ)-δ) n*((a+b-n).choose b:ℝ) := by
  let x := (a:ℝ)+δ
  let y := -δ
  have hx : x+y=a := by unfold x y;ring
  let f := fun j k : ℕ => Ring.choose x j *
    (Ring.choose y (n-j)*(n-j).choose k) * ((a+b-n).choose (a-k):ℝ)
  have hf (j : ℕ) (hj : j ∈ range (n+1)) :
      Ring.choose (a+δ) j*((a+b-j).choose a:ℝ)*Ring.choose (-δ) (n-j)=
      ∑ k ∈ range (a+1), f j k := by
    have h₀ := Finset.mem_range.mp hj
    have h₁ : a+b-j=(n-j)+(a+b-n) := by omega
    have h₂ := Nat.add_choose_eq (n-j) (a+b-n) a
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h₂
    rw [h₁,h₂,Nat.cast_sum,mul_sum,Finset.sum_mul]
    refine sum_congr rfl fun k _ => ?_
    unfold f x y
    rw [Nat.cast_mul]
    ring
  rw [sum_congr rfl hf,sum_comm]
  have hv := sum_congr (s₁:=range (a+1)) rfl
    (fun k hk => outer_sum (b:=b) hx hn (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
  change (∑ k ∈ range (a+1), ∑ j ∈ range (n+1), f j k)=_ at hv
  rw [hv]
  by_cases hna : n≤a
  · rw [upper_range _ hna,← mul_sum,mul_comm]
    congr 1
    rw [show (b:ℝ)-δ=y+b by unfold y;ring,vandermonde]
    simp only [Ring.choose_natCast]
  simp [Nat.choose_eq_zero_of_lt (by omega : a+b-n<b)]

end TracePade

namespace TracePade

open Polynomial Finset

def piece (a b : ℕ) (x : ℝ) : ℝ[X] :=
  ∑ i ∈ range (a+1), C (Ring.choose x i*((a+b-i).choose b:ℝ))*X^i

lemma piece_degree (a b : ℕ) (x : ℝ) : (piece a b x).natDegree≤a := by
  unfold piece
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow];have := Finset.mem_range.mp hi;omega)

lemma piece_coeff (a b : ℕ) (x : ℝ) (i : ℕ) (hi : i≤a+b) :
    (piece a b x).coeff i=Ring.choose x i*((a+b-i).choose b:ℝ) := by
  rw [piece,finsetSum_coeff,sum_eq_single i]
  · rw [coeff_C_mul_X_pow,if_pos rfl]
  · intro j _ hn
    rw [coeff_C_mul_X_pow,if_neg hn.symm]
  intro h
  have hn := mt Finset.mem_range.mpr h
  rw [coeff_C_mul_X_pow,if_pos rfl,Nat.choose_eq_zero_of_lt (by omega : a+b-i<b),
    Nat.cast_zero,mul_zero]

lemma piece_top (a b : ℕ) (x : ℝ) : (piece a b x).coeff a=Ring.choose x a := by
  rw [piece_coeff _ _ _ _ (by omega),Nat.add_sub_cancel_left,Nat.choose_self,Nat.cast_one,mul_one]

lemma contact (a b : ℕ) (δ : ℝ) :
    (PowerSeries.X:PowerSeries ℝ)^(a+b+1) ∣
      (piece a b (b-δ):PowerSeries ℝ)-
      (piece b a (a+δ):PowerSeries ℝ)*PowerSeries.binomialSeries ℝ (-δ) := by
  apply PowerSeries.X_pow_dvd_iff.mpr
  intro n hn
  rw [map_sub,sub_eq_zero,Polynomial.coeff_coe,piece_coeff _ _ _ _ (by omega),
    PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← contact_sum a b n (by omega)]
  apply sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  rw [Polynomial.coeff_coe,piece_coeff _ _ _ _ (by omega),add_comm b a,
    PowerSeries.binomialSeries_coeff,smul_eq_mul,mul_one]

lemma cross_dvd {n : ℕ} (P Q U V : ℝ[X]) (F : PowerSeries ℝ)
    (hp : (PowerSeries.X:PowerSeries ℝ)^n ∣ (P:PowerSeries ℝ)-(Q:PowerSeries ℝ)*F)
    (hu : (PowerSeries.X:PowerSeries ℝ)^n ∣ (U:PowerSeries ℝ)-(V:PowerSeries ℝ)*F) :
    X^n ∣ P*V-U*Q := by
  have h : (PowerSeries.X:PowerSeries ℝ)^n ∣ ((P*V-U*Q:ℝ[X]):PowerSeries ℝ) := by
    rw [Polynomial.coe_sub,Polynomial.coe_mul,Polynomial.coe_mul]
    have hh := dvd_sub (dvd_mul_of_dvd_left hp (V:PowerSeries ℝ))
      (dvd_mul_of_dvd_left hu (Q:PowerSeries ℝ))
    rw [sub_mul,sub_mul,mul_right_comm (Q:PowerSeries ℝ),mul_right_comm (V:PowerSeries ℝ) F,
      mul_comm (V:PowerSeries ℝ) (Q:PowerSeries ℝ),sub_sub_sub_cancel_right] at hh
    exact hh
  rw [Polynomial.X_pow_dvd_iff]
  intro j hj
  simpa only [Polynomial.coeff_coe] using PowerSeries.X_pow_dvd_iff.mp h j hj

lemma cross_eval (P Q U V : ℝ[X]) (m n : ℕ) (hp : P.natDegree ≤ m) (hv : V.natDegree≤n)
    (hQ : Q.natDegree≤n) (hU : U.natDegree < m)
    (hd : X^(m+n) ∣ P*V-U*Q) (z : ℝ) :
    (P*V-U*Q).eval z=P.coeff m*V.coeff n*z^(m+n) := by
  have hl : (P*V).natDegree ≤ m+n := natDegree_mul_le.trans (Nat.add_le_add hp hv)
  have hr : (U*Q).natDegree < m+n := natDegree_mul_le.trans_lt
    (by omega : U.natDegree+Q.natDegree < m+n)
  have he : P*V-U*Q=C (P.coeff m*V.coeff n)*X^(m+n) := by
    ext i
    rw [coeff_C_mul_X_pow]
    rcases lt_trichotomy i (m+n) with hi|rfl|hi
    · rw [if_neg hi.ne,Polynomial.X_pow_dvd_iff.mp hd i hi]
    · rw [if_pos rfl,coeff_sub,coeff_mul_add_eq_of_natDegree_le hp hv,
        coeff_eq_zero_of_natDegree_lt hr,sub_zero]
    · rw [if_neg (Ne.symm hi.ne),coeff_eq_zero_of_natDegree_lt
        (((natDegree_sub_le _ _).trans (max_le hl hr.le)).trans_lt hi)]
  rw [he,eval_mul,eval_C,eval_pow,eval_X]

lemma no_coincidence {a b : ℕ} (ha : 1≤a) {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    {z u : ℝ} (hz : 0<z)
    (h₁ : (piece a b (b-δ)).eval z=(piece b a (a+δ)).eval z*u)
    (h₂ : (piece (a-1) b (b-δ)).eval z=(piece b (a-1) ((a-1:ℕ)+δ)).eval z*u) : False := by
  have hd := cross_dvd (n:=a+b) _ _ _ _ _
    ((pow_dvd_pow _ (by omega : a+b≤a+b+1)).trans (contact a b δ))
    ((pow_dvd_pow _ (by omega : a+b≤a-1+b+1)).trans (contact (a-1) b δ))
  have he := cross_eval _ _ _ _ a b (piece_degree _ _ _) (piece_degree _ _ _) (piece_degree _ _ _)
    ((piece_degree _ _ _).trans_lt (show a-1<a by omega)) hd z
  rw [eval_sub,eval_mul,eval_mul,h₁,h₂,piece_top,piece_top,
    show ∀ A B : ℝ, A*u*B-B*u*A=0 by intros;ring] at he
  have hl : ∀ j : ℕ, (b:ℝ)-δ≠j := by
    intro j
    rcases le_or_gt b j with hj|hj
    · linarith [show (b:ℝ)≤j by exact_mod_cast hj]
    linarith [show (j:ℝ)+1≤b by exact_mod_cast (show j+1≤b by omega)]
  have hr : ∀ j : ℕ, ((a-1:ℕ):ℝ)+δ≠j := by
    intro j
    rcases le_or_gt j (a-1) with hj|hj
    · linarith [show (j:ℝ)≤(a-1:ℕ) by exact_mod_cast hj]
    linarith [show ((a-1:ℕ):ℝ)+1≤j by exact_mod_cast (show (a-1)+1≤j by omega)]
  exact mul_ne_zero (mul_ne_zero (choose_ne _ hl _) (choose_ne _ hr _)) (pow_pos hz _).ne' he.symm

end TracePade

namespace TracePade

open Finset Polynomial

lemma binom_dom {n j : ℕ} {x : ℝ} (hx : (j:ℝ)≤x+1) (hy : x≤n) :
    |Ring.choose x j| ≤ (n.choose j:ℝ) := by
  have hn : (0:ℝ)<j.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  apply le_of_mul_le_mul_left _ hn
  rw [← Ring.choose_natCast]
  have hg : 0≤Ring.choose (n:ℝ) j := by rw [Ring.choose_natCast];positivity
  rw [← abs_of_nonneg hg,← abs_of_pos hn,← abs_mul,← abs_mul,← descending_product,
    ← descending_product,Finset.abs_prod,Finset.abs_prod]
  refine prod_le_prod (fun _ _ => abs_nonneg _) fun i hi => ?_
  have hi' : (i:ℝ)+1≤j := by exact_mod_cast (show i+1≤j from Finset.mem_range.mp hi)
  rw [abs_of_nonneg (by linarith : 0≤x-i),abs_of_nonneg (by linarith : 0≤(n:ℝ)-i)]
  linarith

lemma binom_general {x : ℝ} {n : ℕ} (hx : -1≤x) (hy : x≤n) (j : ℕ) :
    |Ring.choose x j| ≤ (2:ℝ)^n := by
  induction j with
  | zero => rw [Ring.choose_zero_right,abs_one];exact one_le_pow₀ (by norm_num)
  | succ j ih =>
    by_cases h : (j:ℝ)≤x
    · exact (binom_dom (j:=j+1) (by push_cast;linarith) hy).trans
        (by exact_mod_cast Nat.choose_le_two_pow n (j+1))
    have hj : 0<(j:ℝ)+1 := by positivity
    apply le_of_mul_le_mul_left _ hj
    have he := congrArg abs (choose_rec x j)
    rw [abs_mul,abs_mul,abs_of_pos hj] at he
    rw [he]
    exact mul_le_mul (abs_le.mpr (by constructor <;> linarith)) ih (abs_nonneg _) hj.le

lemma mass_right {a b L : ℕ} {δ : ℝ} (h : b≤a) (ha : a≤L) (hd : 0<δ) (hd' : δ<1) :
    FifthApprox.mass (piece b a (a+δ))≤(2:ℝ)^(a+b)*2^(L+1) := by
  have he : (∑ i ∈ range (L+1+1), ((L+1).choose i:ℝ))=2^(L+1) := by
    exact_mod_cast Nat.sum_range_choose (L+1)
  rw [FifthApprox.mass_range _ (Nat.lt_succ_of_le (piece_degree _ _ _)),← he]
  calc
    _ ≤ (2:ℝ)^(a+b)*(∑ i ∈ range (b+1), ((L+1).choose i:ℝ)) := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      have hi' : i≤b := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hx : (i:ℝ)≤a := by exact_mod_cast hi'.trans h
      have hy : (a:ℝ)≤L := by exact_mod_cast ha
      have hb := binom_dom (n:=L+1) (j:=i) (x:=a+δ) (by linarith) (by push_cast;linarith)
      have hn : ((b+a-i).choose a:ℝ)≤(2:ℝ)^(a+b) := by
        exact_mod_cast (Nat.choose_le_two_pow (b+a-i) a).trans
          (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (by omega))
      rw [piece_coeff _ _ _ _ (by omega),abs_mul,abs_of_nonneg (Nat.cast_nonneg
        ((b+a-i).choose a) : 0≤((b+a-i).choose a:ℝ)),mul_comm]
      exact mul_le_mul hn hb (abs_nonneg _) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => by positivity))
      (by positivity)

lemma short_sum {a b : ℕ} {T : ℝ} (ht : 0<T) :
    (∑ i ∈ range (a+1), ((a+b-i).choose b:ℝ)*T^i)*T^b ≤ (T+1)^(a+b) := by
  rw [Finset.sum_mul,add_pow,show a+b+1=b+(a+1) by omega]
  conv_rhs => rw [Finset.sum_range_add]
  apply le_add_of_nonneg_of_le (sum_nonneg (fun _ _ => by positivity))
  refine sum_le_sum fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have h : (a+b-i).choose b≤(a+b).choose (b+i) := by
    rw [Nat.choose_symm_of_eq_add (show a+b-i=b+(a-i) by omega),
        Nat.choose_symm_of_eq_add (show a+b=(b+i)+(a-i) by omega)]
    exact Nat.choose_le_choose _ (by omega)
  rw [one_pow,mul_one,mul_assoc,← pow_add,add_comm i,mul_comm (T^(b+i))]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)

lemma large_eval {a b L : ℕ} {x T : ℝ} (ht : 0<T) (hx : -1≤x) (hy : x≤(L:ℝ)+1) :
    |(piece a b x).eval T|≤ (2:ℝ)^(L+1)*T^a*(1+T⁻¹)^(a+b) := by
  have hv : (piece a b x).natDegree<a+1 := Nat.lt_succ_of_le (piece_degree _ _ _)
  have hy' : x≤((L+1:ℕ):ℝ) := by push_cast;exact hy
  apply le_of_mul_le_mul_right _ (pow_pos ht b)
  have he : (2:ℝ)^(L+1)*T^a*(1+T⁻¹)^(a+b)*T^b=2^(L+1)*(T+1)^(a+b) := by
    rw [show T+1=T*(1+T⁻¹) by rw [mul_add,mul_one,mul_inv_cancel₀ ht.ne'],mul_pow T,pow_add T]
    ring
  rw [he,eval_eq_sum_range' hv]
  apply le_trans _ (mul_le_mul_of_nonneg_left (short_sum (a:=a) (b:=b) ht) (by positivity))
  rw [← mul_assoc,mul_sum]
  apply mul_le_mul_of_nonneg_right _ (pow_pos ht _).le
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [piece_coeff _ _ _ _ (by omega),abs_mul,abs_mul,abs_of_pos (pow_pos ht _),
    abs_of_nonneg (Nat.cast_nonneg ((a+b-i).choose b) : 0≤((a+b-i).choose b:ℝ)),mul_assoc]
  exact mul_le_mul_of_nonneg_right (binom_general hx hy' i) (by positivity)

end TracePade

namespace TracePade
open Finset Polynomial

lemma small_geom {s : ℝ} (hs : 0<s) (hs' : s≤1/2) (j : ℕ) :
    (∑ i ∈ range j, s^i)≤2 := by
  have ht := geom_sum_mul_neg s j
  have hn : 0≤∑ i ∈ range j, s^i := sum_nonneg fun _ _ => by positivity
  nlinarith only [ht,pow_pos hs j,mul_le_mul_of_nonneg_right hs' hn]

lemma binomial_at {s : ℝ} (hs : 0<s) (hs' : s≤1/2) (x : ℝ) :
    HasSum (fun i : ℕ => Ring.choose x i*s^i) ((1+s)^x) := by
  have h : s ∈ Metric.eball (0:ℝ) 1 := by
    rw [Metric.mem_eball,edist_dist]
    simpa [Real.dist_eq,abs_of_pos hs] using (by linarith : s<1)
  have hp := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a:=x)).hasSum_sub h
  simpa only [sub_zero,binomialSeries,FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul] using hp

lemma binomial_cut {s δ : ℝ} (hs : 0<s) (hs' : s≤1/2) (hδ : 0<δ) (hδ' : δ<1) (N : ℕ) :
    |(PowerSeries.trunc N (PowerSeries.binomialSeries ℝ (-δ))).eval s -
      (1+s)^(-δ)| ≤ 2*s^N := by
  let F := PowerSeries.binomialSeries ℝ (-δ)
  have heq : (PowerSeries.trunc N F).eval s=∑ i ∈ range N, Ring.choose (-δ) i*s^i := by
    rw [PowerSeries.trunc_apply,Nat.Ico_zero_eq_range,eval_finsetSum]
    apply sum_congr rfl
    intro i _
    rw [eval_monomial]
    simp [F]
  have hb := (hasSum_nat_add_iff' N).mpr (binomial_at hs hs' (-δ))
  have hg := (hasSum_geometric_of_lt_one hs.le (by linarith : s<1)).mul_right (s^N)
  have hh := hb.norm_le_of_bounded hg (by
    intro i
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos hs _),pow_add]
    have hc : |Ring.choose (-δ) (i+N)|≤1 := by
      simpa using binom_general (n:=0) (x:=-δ) (by linarith) (by push_cast;linarith) (i+N)
    exact mul_le_of_le_one_left (by positivity) hc)
  change |(PowerSeries.trunc N F).eval s-(1+s)^(-δ)|≤_
  rw [heq,abs_sub_comm]
  rw [Real.norm_eq_abs] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ (pow_pos hs _).le
  rw [inv_le_iff_one_le_mul₀ (by linarith : 0<1-s)]
  linarith

lemma reciprocal_bound {s δ : ℝ} {k : ℕ} (hk : 1≤k) (hs : 0<s)
    (hd : δ=1/(k:ℝ)) :
    0<(1+s)^(-δ) ∧ (1+s)^(-δ)≤1 ∧ ((1+s)^(-δ))^k*(1+s)=1 := by
  have hn : 1≤(1+s)^δ := Real.one_le_rpow (by linarith) (by rw [hd];positivity)
  refine ⟨by positivity,?_,?_⟩
  · rw [Real.rpow_neg (by positivity)]
    exact inv_le_one_of_one_le₀ hn
  rw [Real.rpow_neg (by positivity),inv_pow,hd,one_div,
    Real.rpow_inv_natCast_pow (by positivity) (by omega),inv_mul_cancel₀ (by positivity)]

lemma approximate_unit {s u δ : ℝ} {p k : ℕ} (hk : 1≤k) (hs : 0<s) (hs' : s≤1/2)
    (hd : δ=1/(k:ℝ)) (hu : 0≤u) (he : u^k*(1+s)=1+s^p) :
    |u-(1+s)^(-δ)| ≤ s^p ∧ u≤2 := by
  let w := (1+s)^(-δ)
  obtain ⟨hw,hw',hwk⟩ := reciprocal_bound hk hs hd
  have hv : 0<1+s := by positivity
  have hk' : k≠0 := by omega
  have hlow : w≤u := by
    apply le_of_not_gt
    intro h
    have := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h hu hk') hv
    unfold w at this
    rw [he,hwk] at this
    linarith [pow_pos hs p]
  have hhi : u≤w*(1+s^p) := by
    by_contra! h
    have hp : 0<w := hw
    have h₀ := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h (by positivity) hk') hv
    unfold w at h₀
    rw [he,mul_pow,mul_right_comm _ ((1+s^p)^k),hwk,one_mul] at h₀
    have hh : 1+s^p≤(1+s^p)^k := by
      simpa only [pow_one] using pow_le_pow_right₀
        (by linarith [pow_pos hs p] : 1≤1+s^p) hk
    exact h₀.not_ge hh
  have hw'' : w≤1 := hw'
  have hbound : u-w ≤ s^p := by
    nlinarith only [hhi,mul_le_mul_of_nonneg_right hw'' (pow_pos hs p).le]
  refine ⟨by rw [abs_of_nonneg (sub_nonneg.mpr hlow)];exact hbound,?_⟩
  linarith only [hbound,hw'',pow_le_one₀ hs.le (by linarith : s≤1) (n:=p)]

end TracePade

namespace TracePade

open Polynomial Finset FifthApprox

lemma convolution_bound (Q J : ℝ[X]) (hJ : ∀ i, |J.coeff i|≤1) (n : ℕ) :
    |(Q*J).coeff n| ≤ mass Q := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    mass_range _ (by omega : Q.natDegree<Q.natDegree+n+1)]
  apply (abs_sum_le_sum_abs _ _).trans
  have hh : (∑ i ∈ range (n+1), |Q.coeff i|) ≤
      ∑ i ∈ range (Q.natDegree+n+1), |Q.coeff i| :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => abs_nonneg _)
  apply le_trans _ hh
  apply sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hJ _)

lemma bounded_tail {P Q J : ℝ[X]} {N : ℕ} (hd : X^N ∣ P-Q*J)
    (hp : P.natDegree<N) (hJ : ∀ i, |J.coeff i|≤1)
    {s : ℝ} (hs : 0<s) (hs' : s≤1/2) :
    |P.eval s-Q.eval s*J.eval s| ≤ mass Q*(2*s^N) := by
  obtain ⟨R,hR⟩ := hd
  have hh (i : ℕ) : |R.coeff i| ≤ mass Q := by
    rw [← coeff_X_pow_mul R N,← hR,coeff_sub,coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i+N),
      zero_sub,abs_neg]
    exact convolution_bound Q J hJ _
  have hv : |R.eval s| ≤ mass Q*2 := by
    rw [eval_eq_sum_range]
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (small_geom hs hs' (R.natDegree+1)) (mass_basic Q))
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [abs_mul,abs_of_pos (pow_pos hs _)]
    exact mul_le_mul_of_nonneg_right (hh i) (pow_pos hs _).le
  rw [← eval_mul,← eval_sub,hR,eval_mul,eval_pow,eval_X,abs_mul,abs_of_pos (pow_pos hs _),
    mul_comm,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hv (pow_pos hs _).le

lemma pade_remainder {P Q : ℝ[X]} {s u δ : ℝ} {N p k : ℕ}
    (hs : 0<s) (hs' : s≤1/2) (hδ : 0<δ) (hδ' : δ<1)
    (hk : 1≤k) (hd : δ=1/(k:ℝ)) (hu : 0≤u) (he : u^k*(1+s)=1+s^p)
    (hn : N≤p) (hP : P.natDegree<N)
    (hc : (PowerSeries.X:PowerSeries ℝ)^N ∣
      (P:PowerSeries ℝ)-(Q:PowerSeries ℝ)*PowerSeries.binomialSeries ℝ (-δ)) :
    |P.eval s-Q.eval s*u| ≤ 5*mass Q*s^N := by
  let F := PowerSeries.binomialSeries ℝ (-δ)
  let J := PowerSeries.trunc N F
  have hj (i : ℕ) : |J.coeff i|≤1 := by
    unfold J F
    rw [PowerSeries.coeff_trunc]
    split_ifs
    · simpa using binom_general (n:=0) (x:=-δ) (by linarith) (by push_cast;linarith) i
    norm_num
  have hv : (PowerSeries.X:PowerSeries ℝ)^N ∣ (J:PowerSeries ℝ)-F := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro i hi
    rw [map_sub,Polynomial.coeff_coe]
    exact sub_eq_zero.mpr (by unfold J;rw [PowerSeries.coeff_trunc,if_pos hi])
  have hpq : X^N ∣ P-Q*J := by
    apply Polynomial.X_pow_dvd_iff.mpr
    intro i hi
    have h := dvd_sub hc (dvd_mul_of_dvd_right hv (Q:PowerSeries ℝ))
    change (PowerSeries.X:PowerSeries ℝ)^N ∣
      (P:PowerSeries ℝ)-(Q:PowerSeries ℝ)*F-(Q:PowerSeries ℝ)*((J:PowerSeries ℝ)-F) at h
    rw [mul_sub,sub_sub_sub_cancel_right,← Polynomial.coe_mul,← Polynomial.coe_sub] at h
    simpa only [Polynomial.coeff_coe] using PowerSeries.X_pow_dvd_iff.mp h i hi
  have hm := bounded_tail hpq hP hj hs hs'
  have hb : |J.eval s-u|≤3*s^N := by
    have h₁ := (approximate_unit hk hs hs' hd hu he).1
    have h₂ : |J.eval s-(1+s)^(-δ)|≤2*s^N := binomial_cut hs hs' hδ hδ' _
    have h₃ := pow_le_pow_of_le_one hs.le (show s≤1 by linarith) hn
    rw [abs_sub_comm] at h₁
    exact (abs_sub_le _ ((1+s)^(-δ)) _).trans (by linarith)
  have hv' := mass_eval hs.le (show s≤1 by linarith) Q
  rw [show P.eval s-Q.eval s*u=(P.eval s-Q.eval s*J.eval s)+Q.eval s*(J.eval s-u) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  apply (add_le_add hm (mul_le_mul hv' hb (abs_nonneg _) (mass_basic _))).trans
  exact le_of_eq (by ring)

end TracePade

namespace TracePade

open Polynomial Finset FifthApprox

lemma scaled_integral {a b L q l : ℕ} {x : ℝ} (hq : q.Prime) (ha : a≤L)
    (hx : ∃ c : ℤ, x=c/(q:ℝ)^l) :
    IntegralCoeffs (C ((q:ℝ)^(l*L+L/(q-1)))*piece a b x) := by
  intro i
  rw [coeff_C_mul]
  by_cases hi : i≤a
  · obtain ⟨c,rfl⟩ := hx
    rw [piece_coeff _ _ _ _ (by omega),← mul_assoc]
    exact Whole.mul (clear_choose c hq (l:=l) (hi.trans ha)) (Whole.nat _)
  rw [coeff_eq_zero_of_natDegree_lt ((piece_degree _ _ _).trans_lt (by omega : a < i)),mul_zero]
  exact Whole.zero

lemma norm_forces {s T D t : ℝ} {r : ℕ} {c : ℤ}
    (hs : 0<s) (hs' : s<1) (hst : s*T=1) (hc : s+T=c)
    (hd : 0<D) (ht : Whole t) {P Q : ℝ[X]}
    (hp : IntegralCoeffs (C D*P)) (hq : IntegralCoeffs (C D*Q))
    (h : D^2 * |P.eval s-Q.eval s*(t*s^r)| * |P.eval T-Q.eval T*(t*T^r)| < 1) :
    P.eval T=Q.eval T*(t*T^r) := by
  have hf := hp.sub (hq.mul ((IntegralCoeffs.constant ht).mul (IntegralCoeffs.variableX.pow r)))
  have heq (z : ℝ) : (C D*P-C D*Q*(C t*X^r)).eval z=D*(P.eval z-Q.eval z*(t*z^r)) := by
    simp only [eval_sub,eval_mul,eval_C,eval_pow,eval_X]
    ring
  have hv : (C D*P-C D*Q*(C t*X^r)).eval T=0 := by
    apply exact_at_large hs hs' hst hc hf
    rw [heq,heq,abs_mul,abs_mul D,abs_of_pos hd]
    convert! h using 1
    ring
  rw [heq] at hv
  exact sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left hd.ne')

lemma conjugate_side {s T t δ : ℝ} {a b L r : ℕ}
    (ht : 0≤t) (hu : t*s^r≤2) (hst : s*T=1) (hT : 1≤T)
    (ha : b≤a) (hb : a≤L) (hr : b+2*r=L)
    (hδ : 0<δ) (hδ' : δ<1) :
    |(piece a b (b-δ)).eval T-(piece b a (a+δ)).eval T*(t*T^r)| ≤
      3*2^(L+1)*(1+T⁻¹)^(L+b)*T^L := by
  have ht₀ : 0<T := by linarith
  have h₀ : (a:ℝ)≤L := by exact_mod_cast hb
  have h₁ : (b:ℝ)≤a := by exact_mod_cast ha
  have hh : 1≤1+T⁻¹ := le_add_of_nonneg_right (by positivity)
  let B : ℝ := 2^(L+1)*(1+T⁻¹)^(L+b)
  have hB : 0<B := by unfold B;positivity
  have he : t*T^r=t*s^r*T^(2*r) := by
    rw [mul_comm 2 r,pow_mul,sq,← mul_assoc,mul_assoc t,← mul_pow,hst,one_pow,mul_one]
  have hP : |(piece a b (b-δ)).eval T|≤B*T^L := by
    apply (large_eval ht₀ (L:=L) (by linarith) (by linarith)).trans
    unfold B
    rw [mul_right_comm _ (T^a)]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh (by omega)) (by positivity))
      (pow_le_pow_right₀ hT hb) (by positivity) (by positivity)
  have hQ : |(piece b a (a+δ)).eval T|≤B*T^b := by
    apply (large_eval ht₀ (L:=L) (by linarith) (by linarith)).trans
    unfold B
    rw [mul_right_comm _ (T^b)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh (by omega)) (by positivity)) (by positivity)
  have hU : t*T^r≤2*T^(2*r) := by rw [he];exact mul_le_mul_of_nonneg_right hu (by positivity)
  apply (abs_sub _ _).trans
  rw [abs_mul (Polynomial.eval T _),abs_of_nonneg (by positivity : 0≤t*T^r)]
  apply (add_le_add hP (mul_le_mul hQ hU (by positivity) (by positivity))).trans
  rw [show B*T^b*(2*T^(2*r))=2*B*T^L by rw [← hr,pow_add];ring]
  unfold B
  exact le_of_eq (by ring)

lemma product_limit {T s D : ℝ} {L b : ℕ}
    (hs : 0<s) (hT : 1≤T) (hst : s*T=1)
    (h : 60*D^2*2^(3*L+b)*(1+T⁻¹)^(L+b)<T^b) :
    D^2*(5*(2^(L+b)*2^(L+1))*s^(L+b))*(3*2^(L+1)*(1+T⁻¹)^(L+b)*T^L)<1 := by
  calc
    _ = (60*D^2*2^(3*L+b)*(1+T⁻¹)^(L+b))*s^b*(s*T)^L := by
      rw [mul_pow]
      ring
    _ < T^b*s^b*(s*T)^L :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h (by positivity)) (by positivity)
    _ = 1 := by rw [← mul_pow,mul_comm T s,hst,one_pow,one_pow,mul_one]

end TracePade

namespace TracePade

lemma denominator_budget (q l E L : ℕ) (hq : 1<q)
    (he : q^(2*(l*(q-1)+1))≤E^(q-1)) :
    ((q:ℝ)^(l*L+L/(q-1)))^2≤(E:ℝ)^L := by
  have hn : (q^(l*L+L/(q-1)))^2≤E^L := by
    by_contra! h
    have hx := Nat.pow_lt_pow_left h (show q-1≠0 by omega)
    have ha : (l*L+L/(q-1))*2*(q-1)≤2*(l*(q-1)+1)*L := by
      nlinarith only [Nat.div_mul_le_self L (q-1)]
    have hb := Nat.pow_le_pow_right (by omega : 0<q) ha
    have hc := Nat.pow_le_pow_left he L
    rw [← pow_mul,← pow_mul] at hc
    rw [← pow_mul E,← pow_mul q,← pow_mul q,mul_comm L (q-1)] at hx
    exact hx.not_ge (hb.trans hc)
  exact_mod_cast hn

lemma grow_separation {A B : ℝ} (ha : 0<A) (hb : 0<B) {r d : ℕ} (hr : d≤r)
    (h : 60*A^d<B^d) : 60*A^r<B^r := by
  have hab : A≤B := by
    by_contra! hgt
    have hu := pow_le_pow_left₀ hb.le hgt.le d
    linarith only [hu,h,pow_pos ha d]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [pow_add,pow_add,← mul_assoc]
  exact (mul_lt_mul_of_pos_right h (pow_pos ha k)).trans_le
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hab k) (by positivity))

lemma numerical_gap (T : ℝ) (q l E r d B : ℕ) (hq : 1<q) (hE : 0<E)
    (he : q^(2*(l*(q-1)+1))≤E^(q-1)) (hr : d≤r)
    (hb : 1000≤B) (ht : (B:ℝ)≤T)
    (hbase : 60*((E:ℝ)^(q^l+1)*2^(3*(q^l+1)+(q^l-1))*
      (1001/1000)^(q^l+1+(q^l-1)))^d<((B:ℝ)^(q^l-1))^d) :
    let L := (q^l+1)*r
    let b := (q^l-1)*r
    60*((q:ℝ)^(l*L+L/(q-1)))^2*2^(3*L+b)*(1+T⁻¹)^(L+b)<T^b := by
  intro L b
  have ht₀ : (1000:ℝ)≤T := (by exact_mod_cast hb : (1000:ℝ)≤B).trans ht
  have ht' : 0<T := by linarith
  have hα : 1+T⁻¹≤1001/1000 := by
    have hh := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1000) ht₀
    rw [one_div T] at hh
    linarith
  have hB : 0<B := by omega
  have hg := grow_separation (by positivity) (by positivity) hr hbase
  have h₁ := denominator_budget q l E L hq he
  have h₂ : 60*((q:ℝ)^(l*L+L/(q-1)))^2*2^(3*L+b)*(1+T⁻¹)^(L+b) ≤
      60*(E:ℝ)^L*2^(3*L+b)*(1001/1000)^(L+b) := by gcongr
  apply lt_of_le_of_lt h₂
  have hs : 60*(E:ℝ)^L*2^(3*L+b)*(1001/1000)^(L+b)<(B:ℝ)^b := by
    rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul] at hg
    convert! hg using 1
    unfold L b
    ring
  exact hs.trans_le (pow_le_pow_left₀ (by positivity) ht _)

lemma sizes (T : ℝ) {q l r : ℕ}
    (h : (q=2 ∧ l=1 ∧ 2≤r ∧ 33500000≤T) ∨
      (q=3 ∧ l=1 ∧ 1≤r ∧ 33500000≤T) ∨
      (q=2 ∧ l=2 ∧ 2≤r ∧ 131000≤T) ∨
      (q=5 ∧ l=1 ∧ 1≤r ∧ 118000≤T)) :
    let L := (q^l+1)*r
    let b := (q^l-1)*r
    60*((q:ℝ)^(l*L+L/(q-1)))^2*2^(3*L+b)*(1+T⁻¹)^(L+b)<T^b := by
  rcases h with ⟨rfl,rfl,hr,ht⟩|⟨rfl,rfl,hr,ht⟩|⟨rfl,rfl,hr,ht⟩|⟨rfl,rfl,hr,ht⟩
  · exact numerical_gap T 2 1 16 r 2 33500000 (by decide) (by decide)
      (by decide) hr (by decide) (by norm_num;exact ht) (by norm_num)
  · exact numerical_gap T 3 1 27 r 1 33500000 (by decide) (by decide)
      (by decide) hr (by decide) (by norm_num;exact ht) (by norm_num)
  · exact numerical_gap T 2 2 64 r 2 131000 (by decide) (by decide)
      (by decide) hr (by decide) (by norm_num;exact ht) (by norm_num)
  · exact numerical_gap T 5 1 64 r 1 118000 (by decide) (by decide)
      (by decide) hr (by decide) (by norm_num;exact ht) (by norm_num)

end TracePade

namespace TracePade

open Polynomial Finset FifthApprox

set_option maxHeartbeats 680000 in
lemma exact_pair {s T : ℝ} {q l p a b L r t : ℕ} {c : ℤ} (hq : q.Prime)
    (hk : 1<q^l) (hs : 0<s) (hs' : s≤1/2) (hT : 1≤T) (hst : s*T=1) (hc : s+T=c)
    (ha : b≤a) (hb : a≤L) (hl : L≤a+1) (hr : b+2*r=L)
    (hn : L+b+1=p)
    (he : ((t:ℝ)*s^r)^(q^l)*(1+s)=1+s^p)
    (hsize : 60*((q:ℝ)^(l*L+L/(q-1)))^2*2^(3*L+b)*(1+T⁻¹)^(L+b)<T^b) :
    let δ := 1/(q:ℝ)^l
    (piece a b (b-δ)).eval T=(piece b a (a+δ)).eval T*(t*T^r) := by
  let δ := 1/(q:ℝ)^l
  let D := (q:ℝ)^(l*L+L/(q-1))
  have hq₀ := hq.pos
  have hk₁ : (1:ℝ)<(q:ℝ)^l := by exact_mod_cast hk
  have hδ : 0<δ := by unfold δ;positivity
  have hδ' : δ<1 := (div_lt_one (by positivity)).mpr hk₁
  have hδ₀ : δ=1/((q^l:ℕ):ℝ) := by rw [Nat.cast_pow]
  let P := piece a b (b-δ)
  let Q := piece b a (a+δ)
  have hpi : IntegralCoeffs (C D*P) := by
    refine scaled_integral hq hb ⟨(b:ℤ)*q^l-1,?_⟩
    unfold δ
    push_cast
    field_simp
  have hqi : IntegralCoeffs (C D*Q) := by
    refine scaled_integral hq (ha.trans hb) ⟨(a:ℤ)*q^l+1,?_⟩
    unfold δ
    push_cast
    field_simp
  have hsmall : |P.eval s-Q.eval s*(t*s^r)| ≤ 5*(2^(L+b)*2^(L+1))*s^(L+b) := by
    have h₁ := pade_remainder (P:=P) (Q:=Q) hs hs' hδ hδ' hk.le hδ₀ (by positivity) he
      (show a+b+1≤p by omega) ((piece_degree _ _ _).trans_lt (by omega : a<a+b+1))
      (contact a b δ)
    have hv := mass_right ha hb hδ hδ'
    have hmass : mass Q≤2^(L+b)*2^(L+1) := hv.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity))
    exact h₁.trans (mul_le_mul (mul_le_mul_of_nonneg_left hmass (by norm_num))
      (pow_le_pow_of_le_one hs.le (by linarith) (by omega)) (by positivity) (by positivity))
  have hu := (approximate_unit hk.le hs hs' hδ₀ (by positivity) he).2
  have hbig := conjugate_side (Nat.cast_nonneg t) hu hst hT ha hb hr hδ hδ'
  change P.eval T=Q.eval T*(t*T^r)
  refine norm_forces hs (by linarith) hst hc (by unfold D;positivity : 0<D) (Whole.nat t) hpi hqi ?_
  exact lt_of_le_of_lt (mul_le_mul (mul_le_mul_of_nonneg_left hsmall (sq_nonneg D)) hbig
    (abs_nonneg _) (by positivity)) (product_limit hs hT hst hsize)

theorem binomial_gap {s T : ℝ} {q l r p t : ℕ} {c : ℤ} (hq : q.Prime)
    (hk : 1<q^l) (hs : 0<s) (hs' : s≤1/2) (hT : 1≤T) (hst : s*T=1) (hc : s+T=c)
    (hr : 0<r) (hn : 2*q^l*r+1=p)
    (he : ((t:ℝ)*s^r)^(q^l)*(1+s)=1+s^p)
    (hsize : let L := (q^l+1)*r
             let b := (q^l-1)*r
             60*((q:ℝ)^(l*L+L/(q-1)))^2*2^(3*L+b)*(1+T⁻¹)^(L+b)<T^b) :
    False := by
  let L := (q^l+1)*r
  let b := (q^l-1)*r
  have hh : b+2*r=L := by
    unfold b L
    rw [← add_mul,show q^l-1+2=q^l+1 by omega]
  have hp : L+b+1=p := by
    unfold b L
    rw [← add_mul,show q^l+1+(q^l-1)=2*q^l by omega,hn]
  have hq₀ := hq.pos
  have hq₁ : (1:ℝ)<(q:ℝ)^l := by exact_mod_cast hk
  have hδ' : 1/(q:ℝ)^l<1 := (div_lt_one (by positivity)).mpr hq₁
  exact no_coincidence (a:=L) (b:=b) (by omega) (by positivity) hδ'
    (lt_of_lt_of_le zero_lt_one hT)
    (exact_pair hq hk hs hs' hT hst hc (by omega) le_rfl (by omega) hh hp he hsize)
    (exact_pair hq hk hs hs' hT hst hc (by omega) (by omega) (by omega) hh hp he hsize)

end TracePade

namespace TracePade

open Polynomial Polynomial.Chebyshev

lemma reciprocal_seed {x : ℕ} (hx : 4≤x) :
    ∃ s u : ℝ, 0<s ∧ s≤1/2 ∧ 1≤u ∧ s*u=1 ∧
      s+u=((2*((x:ℤ)-1):ℤ):ℝ) ∧ 2*(x:ℝ)-3≤u ∧
      2*(((x:ℤ)-1:ℤ):ℝ)*s=1+s^2 := by
  have h : (2:ℝ)<(((x:ℤ)-1:ℤ):ℝ) := by push_cast;linarith [show 4≤(x:ℝ) by exact_mod_cast hx]
  obtain ⟨s,hs,hs',he⟩ := Ramified.choose_inverse h.le h
  have ht : s+s⁻¹=((2*((x:ℤ)-1):ℤ):ℝ) := by
    apply mul_right_cancel₀ hs.ne'
    rw [add_mul,inv_mul_cancel₀ hs.ne',Int.cast_mul,Int.cast_ofNat]
    linear_combination -he
  have hl : 2*(x:ℝ)-3 ≤ s⁻¹ := by push_cast at ht;linarith
  exact ⟨s,s⁻¹,hs,by linarith,by linarith [show 4≤(x:ℝ) by exact_mod_cast hx],
    mul_inv_cancel₀ hs.ne',ht,hl,he⟩

lemma pure_trace {x n k t : ℕ} {s : ℝ} {r : ℕ}
    (hn : 2*k*r+1=n) (hs : 0<s) (he : 2*(((x:ℤ)-1:ℤ):ℝ)*s=1+s^2)
    (hv : (T ℤ (n:ℤ)).eval ((x:ℤ)-1)+1=(x:ℤ)*(t:ℤ)^(2*k)) :
    ((t:ℝ)*s^r)^k*(1+s)=1+s^n := by
  have ht := Ramified.normalized_trace _ _ he n
  have hxx : 2*(x:ℝ)*s=(1+s)^2 := by
    push_cast at he
    linear_combination he
  have hh : 2*(((T ℤ (n:ℤ)).eval ((x:ℤ)-1)+1:ℤ):ℝ)*s^n=(1+s^n)^2 := by
    rw [show 2*n=n+n by omega,pow_add] at ht
    push_cast
    linear_combination ht
  rw [hv] at hh
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_natCast] at hh
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [← hn,pow_succ] at hh ⊢
  linear_combination hh-(t:ℝ)^(2*k)*s^(2*k*r)*hxx

theorem regular_index {x t k r : ℕ} (hr : 0<r)
    (hc : (k=2 ∧ 2≤r ∧ 16777216≤x) ∨ (k=3 ∧ 16777216≤x) ∨
      (k=4 ∧ 2≤r ∧ 65536≤x) ∨ (k=5 ∧ 59049≤x)) :
    (T ℤ ((2*k*r+1:ℕ):ℤ)).eval ((x:ℤ)-1)+1≠(x:ℤ)*(t:ℤ)^(2*k) := by
  intro hv
  obtain ⟨s,u,hs,hs',hu,hst,hcu,hu',he⟩ := reciprocal_seed (by omega : 4≤x)
  have ht := pure_trace (k:=k) (r:=r) rfl hs he hv
  have h₀ (B : ℕ) (hb : B≤x) : 2*(B:ℝ)-3≤u := by
    have : (B:ℝ)≤x := by exact_mod_cast hb
    linarith
  rcases hc with ⟨rfl,hr',hx⟩|⟨rfl,hx⟩|⟨rfl,hr',hx⟩|⟨rfl,hx⟩
  · have hu₀ : (33500000:ℝ)≤u := by
      have hh := h₀ _ hx
      norm_num at hh
      exact le_trans (by norm_num) hh
    exact binomial_gap (q:=2) (l:=1) (by decide) (by decide) hs hs' hu hst hcu hr rfl ht
      (sizes u (q:=2) (l:=1) (r:=r) (Or.inl ⟨rfl,rfl,hr',hu₀⟩))
  · have hu₀ : (33500000:ℝ)≤u := by
      have hh := h₀ _ hx
      norm_num at hh
      exact le_trans (by norm_num) hh
    exact binomial_gap (q:=3) (l:=1) (by decide) (by decide) hs hs' hu hst hcu hr rfl ht
      (sizes u (q:=3) (l:=1) (r:=r) (Or.inr (Or.inl ⟨rfl,rfl,hr,hu₀⟩)))
  · have hu₀ : (131000:ℝ)≤u := by
      have hh := h₀ _ hx
      norm_num at hh
      exact le_trans (by norm_num) hh
    exact binomial_gap (q:=2) (l:=2) (by decide) (by decide) hs hs' hu hst hcu hr rfl ht
      (sizes u (q:=2) (l:=2) (r:=r) (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,hr',hu₀⟩))))
  · have hu₀ : (118000:ℝ)≤u := by
      have hh := h₀ _ hx
      norm_num at hh
      exact le_trans (by norm_num) hh
    exact binomial_gap (q:=5) (l:=1) (by decide) (by decide) hs hs' hu hst hcu hr rfl ht
      (sizes u (q:=5) (l:=1) (r:=r) (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,hr,hu₀⟩))))

end TracePade

end TwoLogs
end

theorem OMA.solution : OMA.R_arxiv_1801_04770_R2_H1_R2_H1_R1.H3 := by
  intro x t r hx hr
  exact TwoLogs.TracePade.regular_index (x:=x) (t:=t) (k:=5) hr
    (Or.inr (Or.inr (Or.inr ⟨rfl,hx⟩)))
