import OMAReductions.R_arxiv_1801_04770_R2_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# Odd squarefree twists with 300 < d ≤ 600

A single point would force an ideal class of order 2e. The quadratic
ideal lemmas, order argument, reduction, and structure of the finite
certificates are adapted from @Antimony67's proof for d ≤ 300, at
https://github.com/lefttosolve2/open-math-agents/blob/044bc6b71288d0afed0521973d08c4339dc15a0a/proofs/arxiv-1801.04770.R2.H2.R1.H1.R1.H1.lean

Here the reduced leading coefficient is bounded by 40. We check a new
table of principal powers and eliminate the surviving classes by local
tests, by a small nonsquare norm, or by the following cubic argument.

For d = 443 the trace in one lattice descends to a cubic Thue equation.
It would produce three norm-one elements independent modulo squares
in an integral cubic order, as witnessed modulo 8. Packing their logs
at two real places forces distinct products whose difference has absolute
norm less than one. The integral scalar height inequality forces equality.
This uses the scalar case of simultaneous adelic comparison (Theorem 1.3
in Simultaneous adelic comparison and arithmetic tensor geometry), proved
here from the three real embeddings and the explicit norm form.
-/

-- Credit: @Antimony67
-- Parent branch by @walterreade, https://lefttosolve.com/r/147694
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383439
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383195

namespace OMA.SmallOddOrders
open scoped nonZeroDivisors

section Ideals
open Ideal
variable {R : Type} [CommRing R]

lemma mem_first (a b : R) : a ∈ Ideal.span ({a,b} : Set R) :=
  Ideal.subset_span (by simp)

lemma mem_second (a b : R) : b ∈ Ideal.span ({a,b} : Set R) :=
  Ideal.subset_span (by simp)

lemma pair_upper (a b x : R) :
    Ideal.span {a,x} * Ideal.span {b,x} ≤ Ideal.span ({a*b,x} : Set R) := by
  rw [Ideal.mul_le]
  intro s hs t ht
  obtain ⟨i,j,rfl⟩ := Ideal.mem_span_pair.mp hs
  obtain ⟨m,n,rfl⟩ := Ideal.mem_span_pair.mp ht
  exact Ideal.mem_span_pair.mpr ⟨i*m,i*n*a+j*m*b+j*n*x,by ring⟩

lemma combine {J : Ideal R} {a b x : R} (hs : IsCoprime a b)
    (ha : a*x ∈ J) (hb : b*x ∈ J) : x ∈ J := by
  obtain ⟨i,j,h⟩ := hs
  have he := J.add_mem (J.mul_mem_left i ha) (J.mul_mem_left j hb)
  rwa [← mul_assoc,← mul_assoc,← add_mul,h,one_mul] at he

lemma odd_part {p : ℕ} {a x y : R} (h : IsCoprime a 2)
    (hs : x+y=4) (hn : x*y=2*a^p) (j : ℕ) (hj : 1 ≤ j) (hu : j ≤ p) :
    (Ideal.span ({a,x} : Set R))^j = Ideal.span {a^j,x} := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hj₀ : j = 0
    · simp [hj₀]
    rw [pow_succ,ih (by omega) (by omega),pow_succ]
    refine le_antisymm (pair_upper _ _ _) ?_
    rw [Ideal.span_insert,sup_le_iff]
    let J : Ideal R := Ideal.span {a^j,x} * Ideal.span {a,x}
    have ha : a^j*a ∈ J := Ideal.mul_mem_mul (mem_first _ _) (mem_first _ _)
    have hx : x*x ∈ J := Ideal.mul_mem_mul (mem_second _ _) (mem_second _ _)
    have hxa : a*x ∈ J := by
      rw [mul_comm]
      exact Ideal.mul_mem_mul (mem_second _ _) (mem_first _ _)
    have hpow : a^p ∈ J := by
      obtain ⟨k,hk⟩ := pow_dvd_pow a hu
      rw [hk,pow_succ]
      exact J.mul_mem_right _ ha
    have h₄ : (4:R)*x ∈ J := by
      have hEq : (4:R)*x = x*x+2*a^p := by rw [← hn,← hs]; ring
      rw [hEq]
      exact J.add_mem hx (J.mul_mem_left 2 hpow)
    have hcop : IsCoprime a (4:R) := by
      convert (show IsCoprime a ((2:R)^2) from h.pow_right) using 1
      norm_num
    exact ⟨(Ideal.span_singleton_le_iff_mem J).mpr ha,
      (Ideal.span_singleton_le_iff_mem J).mpr (combine hcop hxa h₄)⟩


lemma above_two {a x y : R} (hc : IsCoprime a 2)
    (hs : x+y=4) (hn : x*y=2*a) :
    (Ideal.span ({2,x} : Set R))^2 = Ideal.span {2} := by
  let P : Ideal R := Ideal.span {2,x}
  have hx : x ∈ P := mem_second _ _
  have h2 : (2:R) ∈ P := mem_first _ _
  rw [sq]
  refine le_antisymm ?_ ?_
  · rw [Ideal.mul_le]
    intro i hi j hj
    obtain ⟨r,s,rfl⟩ := Ideal.mem_span_pair.mp hi
    obtain ⟨t,u,rfl⟩ := Ideal.mem_span_pair.mp hj
    apply Ideal.mem_span_singleton.mpr
    have hx' : x*x=4*x-2*a := by rw [← hn,← hs];ring
    refine ⟨2*r*t+r*u*x+s*t*x+s*u*(2*x-a),?_⟩
    linear_combination (s*u)*hx'
  apply (Ideal.span_singleton_le_iff_mem (P*P)).mpr
  have hy : y ∈ P := by
    rw [show y=(2:R)*2-x by rw [show (2:R)*2=4 by norm_num,←hs];ring]
    exact P.sub_mem (P.mul_mem_left 2 h2) hx
  have ha : a*2 ∈ P*P := by
    rw [mul_comm a 2,← hn]
    exact Ideal.mul_mem_mul hx hy
  exact combine hc ha (Ideal.mul_mem_mul h2 h2)

lemma strand {a x y : R} (hc : IsCoprime a 2)
    (hn : x*y=2*a) :
    Ideal.span ({2,x} : Set R) * Ideal.span {a,x} = Ideal.span {x} := by
  let J : Ideal R := Ideal.span {2,x} * Ideal.span {a,x}
  refine le_antisymm ((pair_upper _ _ _).trans ?_) ?_
  · rw [(Ideal.span_pair_eq_span_right_iff_dvd).mpr (show x ∣ 2*a from ⟨y,hn.symm⟩)]
  apply (Ideal.span_singleton_le_iff_mem J).mpr
  have ha : a*x ∈ J := by
    rw [mul_comm]
    exact Ideal.mul_mem_mul (mem_second _ _) (mem_first _ _)
  exact combine hc ha (Ideal.mul_mem_mul (mem_first _ _) (mem_second _ _))

variable [IsDomain R]

lemma principal_cancel {I J : Ideal R} {x : R} (hx : x ≠ 0)
    (h : I*J = Ideal.span {x}) (hi : ∃ a, I = Ideal.span {a}) :
    ∃ b, J = Ideal.span {b} := by
  obtain ⟨a,rfl⟩ := hi
  have hm : x ∈ Ideal.span {a} * J := by rw [h]; exact Ideal.subset_span (by simp)
  obtain ⟨b,_,hb⟩ := Ideal.mem_span_singleton_mul.mp hm
  have ha : a ≠ 0 := fun e => hx (by rw [← hb,e,zero_mul])
  refine ⟨b,(Ideal.span_singleton_mul_right_inj ha).mp ?_⟩
  rw [h,Ideal.span_singleton_mul_span_singleton,hb]

lemma double_strand {P I : Ideal R} {x : R} {e : ℕ} (hx : x ≠ 0)
    (h2 : (2:R) ≠ 0) (hP : P^2 = Ideal.span {2}) (h : P*I^e = Ideal.span {x}) :
    ∃ z : R, z ≠ 0 ∧ I^(2*e) = Ideal.span {z} := by
  have hh : Ideal.span {2} * I^(2*e) = Ideal.span {x^2} := by
    rw [← hP,Nat.mul_comm 2 e,pow_mul,← mul_pow,h,Ideal.span_singleton_pow]
  have hm : x^2 ∈ Ideal.span {2} * I^(2*e) := by
    rw [hh]; exact Ideal.subset_span (by simp)
  obtain ⟨z,_,hz⟩ := Ideal.mem_span_singleton_mul.mp hm
  refine ⟨z,fun e => (pow_ne_zero 2 hx) (by rw [← hz,e,mul_zero]),
    (Ideal.span_singleton_mul_right_inj h2).mp ?_⟩
  rw [hh,Ideal.span_singleton_mul_span_singleton,hz]

/-- The nonzero principal power supplies invertibility. -/
theorem order_witness {I : Ideal R} {n : ℕ} (hn : n ≠ 0)
    (hz : ∃ z : R, z ≠ 0 ∧ I^n = Ideal.span {z}) :
    ∃ g : ClassGroup R, orderOf g ∣ n ∧
      ∀ k : ℕ, orderOf g ∣ k ↔ ∃ b : R, b ≠ 0 ∧ I^k = Ideal.span {b} := by
  obtain ⟨z,hz,he⟩ := hz
  have hu : IsUnit (I : FractionalIdeal R⁰ (FractionRing R)) := by
    apply (isUnit_pow_iff hn).mp
    rw [← FractionalIdeal.coeIdeal_pow,he]
    exact IsUnit.of_mul_eq_one _ (FractionalIdeal.coe_ideal_span_singleton_mul_inv
      (FractionRing R) hz)
  let U := hu.unit
  have hU : (U : FractionalIdeal R⁰ (FractionRing R)) = I := hu.unit_spec
  let g := ClassGroup.mk (FractionRing R) U
  have h (k : ℕ) : orderOf g ∣ k ↔ ∃ b : R, b ≠ 0 ∧ I^k = Ideal.span {b} := by
    have hk : (↑(U^k) : FractionalIdeal R⁰ (FractionRing R)) = ↑(I^k) := by
      rw [Units.val_pow_eq_pow_val,hU,FractionalIdeal.coeIdeal_pow]
    unfold g
    rw [orderOf_dvd_iff_pow_eq_one,← map_pow]
    exact ClassGroup.mk_eq_one_of_coe_ideal hk
  exact ⟨g,(h n).mpr ⟨z,hz,he⟩,h⟩

/-- A principal power at exponent 2k with e=k(2m+1) makes
P I^k principal. This supplies an element root up to association. -/
lemma principal_descent {P I : Ideal R} {x : R} {k m e : ℕ} (hx : x ≠ 0)
    (hP : P^2 = Ideal.span {2}) (h : P*I^e = Ideal.span {x})
    (he : e=k*(2*m+1)) (hi : ∃ y, I^(2*k) = Ideal.span {y}) :
    ∃ b : R, Associated (b^(2*m+1)) (2^m*x) := by
  have ht : (I^(2*k))^m * (P*I^k) = Ideal.span {x} := by
    rw [← pow_mul,← h,he,show k*(2*m+1)=2*k*m+k by ring,pow_add]
    exact mul_left_comm _ _ _
  have hm : ∃ y, (I^(2*k))^m = Ideal.span {y} := by
    obtain ⟨y,hy⟩ := hi
    exact ⟨y^m,by rw [hy,Ideal.span_singleton_pow]⟩
  obtain ⟨b,hb⟩ := principal_cancel hx ht hm
  refine ⟨b,Ideal.span_singleton_eq_span_singleton.mp ?_⟩
  rw [← Ideal.span_singleton_pow,← hb,mul_pow,← pow_mul,← he,pow_succ,
    pow_mul,hP,mul_assoc,h,Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton]

end Ideals

section Euclidean

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/oeis-a230596.R1.H2.R1.lean#L115-L178 (via LTS Wiki)
lemma normPositive {y : (Zsqrtd (-2))} (hy : y ≠ 0) : 0 < y.norm :=
  lt_of_le_of_ne (Zsqrtd.norm_nonneg (by decide) y) (Ne.symm (fun h => hy ((Zsqrtd.norm_eq_zero_iff (by decide) y).mp h)))

lemma bmodSquare (a : ℤ) (m : ℕ) (hm : 0 < m) :
    4*a.bmod m*a.bmod m ≤ (m:ℤ)*m := by
  have h1 := Int.le_bmod (x:=a) hm
  have h2 := Int.bmod_lt (x:=a) hm
  have hx : 0 ≤ (m:ℤ) + 2*a.bmod m := by omega
  have hy : 0 ≤ (m:ℤ) - 2*a.bmod m := by omega
  nlinarith [mul_nonneg hx hy]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/oeis-a230596.R1.H2.R1.lean#L127-L157 (via LTS Wiki)
lemma hasEuclideanQuotient (x y : (Zsqrtd (-2))) (hy : y ≠ 0) :
    ∃ q : (Zsqrtd (-2)), (x-y*q).norm < y.norm := by
  let roundedQuotient (x y : (Zsqrtd (-2))) : (Zsqrtd (-2)) :=
    let a := x * star y
    let m := y.norm.natAbs
    ⟨a.re.bdiv m, a.im.bdiv m⟩
  refine ⟨roundedQuotient x y, ?_⟩
  let a := x*star y
  let m := y.norm.natAbs
  have hpos := normPositive hy
  have hcast : (m:ℤ)=y.norm := Int.natAbs_of_nonneg hpos.le
  have hm : 0 < m := by omega
  have hprod : (x-y*roundedQuotient x y)*star y =
      (⟨a.re.bmod m,a.im.bmod m⟩ : (Zsqrtd (-2))) := by
    calc
      _ = a - (y.norm:(Zsqrtd (-2)))*roundedQuotient x y := by dsimp [a]; rw [Zsqrtd.norm_eq_mul_conj]; ring
      _ = _ := by
        ext
        · change a.re-(y.norm*(a.re.bdiv m)+(-2)*0*(a.im.bdiv m)) = a.re.bmod m
          rw [← hcast, Int.bmod_eq_self_sub_mul_bdiv]; ring
        · change a.im-(y.norm*(a.im.bdiv m)+0*(a.re.bdiv m)) = a.im.bmod m
          rw [← hcast, Int.bmod_eq_self_sub_mul_bdiv]; ring
  have hn := congrArg Zsqrtd.norm hprod
  rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj] at hn
  change _ = a.re.bmod m*a.re.bmod m-(-2)*a.im.bmod m*a.im.bmod m at hn
  have h1 := bmodSquare a.re m hm
  have h2 := bmodSquare a.im m hm
  rw [hcast] at h1 h2
  have hlt : (x-y*roundedQuotient x y).norm*y.norm < y.norm*y.norm := by
    nlinarith [mul_pos hpos hpos]
  exact (mul_lt_mul_iff_left₀ hpos).mp hlt

-- Source: adapted from the EuclideanDomain construction in irreduciblePrime in the same file.
lemma principal_two (I : Ideal (Zsqrtd (-2))) :
    ∃ b : Zsqrtd (-2), I = Ideal.span {b} := by
  classical
  let quo (x y : (Zsqrtd (-2))) : (Zsqrtd (-2)) := if hy : y = 0 then 0 else Classical.choose (hasEuclideanQuotient x y hy)
  let _ : EuclideanDomain (Zsqrtd (-2)) := {
    (inferInstance : CommRing (Zsqrtd (-2))), (inferInstance : Nontrivial (Zsqrtd (-2))) with
    quotient := quo
    remainder := fun x y => x-y*quo x y
    quotient_zero := fun x => by simp [quo]
    quotient_mul_add_remainder_eq := fun x y => by ring
    r := fun x y => x.norm.natAbs < y.norm.natAbs
    r_wellFounded := (measure (Int.natAbs ∘ Zsqrtd.norm)).wf
    remainder_lt := fun x y hy => by
      have h : (x-y*quo x y).norm < y.norm := by simpa [quo,hy] using Classical.choose_spec (hasEuclideanQuotient x y hy)
      have h1 := Zsqrtd.norm_nonneg (by decide) (x-y*quo x y)
      have h2 := Zsqrtd.norm_nonneg (by decide) y
      omega
    mul_left_not_lt := fun x y hy => by
      rw [Zsqrtd.norm_mul, Int.natAbs_mul]
      have hp : 0<y.norm.natAbs := by have := normPositive hy; omega
      exact not_lt_of_ge (Nat.le_mul_of_pos_right _ hp) }
  exact ⟨_,(Ideal.span_singleton_generator I).symm⟩

end Euclidean

section Roots
open Zsqrtd

lemma neg_domain {D : ℤ} (hD : D < 0) : IsDomain (Zsqrtd D) := by
  have : NoZeroDivisors (Zsqrtd D) := by
    constructor
    intro x y h
    have hn := congrArg Zsqrtd.norm h
    rw [Zsqrtd.norm_mul,Zsqrtd.norm_zero,mul_eq_zero,
      Zsqrtd.norm_eq_zero_iff hD,Zsqrtd.norm_eq_zero_iff hD] at hn
    exact hn
  exact NoZeroDivisors.to_isDomain _

lemma sign_unit {D : ℤ} (hD : D ≤ -2) (u : (Zsqrtd D)ˣ) :
    (u : Zsqrtd D) = 1 ∨ (u : Zsqrtd D) = -1 := by
  have h := (Zsqrtd.norm_eq_one_iff' (by omega : D ≤ 0) (u : Zsqrtd D)).mpr u.isUnit
  let w : Zsqrtd D := u
  change w.re*w.re-D*w.im*w.im = 1 at h
  have h0 : w.im = 0 := by
    by_contra hne
    have h1 : 1 ≤ w.im^2 := by have := sq_pos_of_ne_zero hne;omega
    nlinarith [mul_le_mul_of_nonneg_right hD (sq_nonneg w.im),sq_nonneg w.re]
  rw [h0] at h
  have h2 : w.re^2 = 1^2 := by linarith
  change w=1 ∨ w = -1
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with hr|hr
  · left;ext <;> simp [hr,h0]
  · right;ext <;> simp [hr,h0]

lemma norm_pow_int {D : ℤ} (a : Zsqrtd D) (m : ℕ) : (a^m).norm = a.norm^m :=
  map_pow (Zsqrtd.normMonoidHom (d:=D)) a m

end Roots
section Normalize
open Zsqrtd

lemma im_dvd_pow {D : ℤ} (v : Zsqrtd D) {t : ℤ} (ht : t ∣ v.im) (n : ℕ) :
    t ∣ (v^n).im := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Zsqrtd.im_mul]
    exact dvd_add (dvd_mul_of_dvd_right ht _) (dvd_mul_of_dvd_left ih _)

/-- The real part of a root must be ±2. After dividing its square by
two, all imaginary parts of the new powers retain the needed factor. -/
lemma root_real {d a m y : ℕ} [IsDomain (Zsqrtd (-(2*(d:ℤ))))]
    (b : Zsqrtd (-(2*(d:ℤ))))
    (hb : b^(2*m+1) = (((2:ℤ)^m:ℤ):Zsqrtd (-(2*(d:ℤ))))*⟨2,(y:ℤ)⟩)
    (hn : b.norm=2*(a:ℤ)) : b.re=2 ∨ b.re= -2 := by
  let D := -(2*(d:ℤ))
  have h2 : (2:ℤ) ∣ b.re := by
    have hh : (2:ℤ) ∣ b.re^2 := by
      refine ⟨(a:ℤ)-d*b.im*b.im,?_⟩
      rw [Zsqrtd.norm_def] at hn
      linarith only [hn]
    exact (show Prime (2:ℤ) by norm_num).dvd_of_dvd_pow hh
  obtain ⟨t,ht⟩ := h2
  let γ : Zsqrtd D := ⟨2*t^2-(d:ℤ)*b.im^2,2*t*b.im⟩
  let z : Zsqrtd D := ⟨2,(y:ℤ)⟩
  have hγ : b^2 = (2:Zsqrtd D)*γ := by
    ext <;> simp [sq,ht,γ,D] <;> ring
  have he : γ^m*b = z := by
    apply mul_left_cancel₀ (show (2:Zsqrtd D)^m ≠ 0 by
      apply pow_ne_zero
      intro h
      have hh := congrArg Zsqrtd.re h
      norm_num at hh)
    rw [pow_succ,pow_mul,hγ,mul_pow,Int.cast_pow] at hb
    rw [← mul_assoc]
    simpa only [Int.cast_ofNat] using hb
  have hd : t ∣ γ.im := dvd_mul_of_dvd_left (dvd_mul_left t 2) _
  obtain ⟨q,hq⟩ := im_dvd_pow γ hd m
  have hh := congrArg Zsqrtd.re he
  rw [Zsqrtd.re_mul,ht,hq] at hh
  have hu : t ∣ 1 := by
    refine ⟨(γ^m).re-(d:ℤ)*q*b.im,?_⟩
    change _ = (2:ℤ) at hh
    dsimp only [D] at hh
    linarith only [hh]
  rcases Int.isUnit_eq_one_or (isUnit_iff_dvd_one.mpr hu) with ht'|ht' <;> omega

end Normalize


section Expansion
open Finset Zsqrtd

lemma re_range {D : ℤ} (n : ℕ) (f : ℕ → Zsqrtd D) :
    (∑ j ∈ range n, f j).re = ∑ j ∈ range n, (f j).re := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,sum_range_succ,Zsqrtd.re_add,ih]

lemma just_odd (f : ℕ → ℤ) (m : ℕ) (hz : ∀ i ≤ m, f (2*i)=0) :
    (∑ i ∈ range (2*m+1+1), f i) = ∑ j ∈ range (m+1), f (2*j+1) := by
  induction m with
  | zero =>
    rw [sum_range_succ,sum_range_succ,hz 0 (by omega)]
    simp
  | succ m ih =>
    rw [show 2*(m+1)+1+1=2*m+1+1+1+1 by omega,sum_range_succ,
      sum_range_succ,ih (fun i hi => hz i (by omega)),sum_range_succ (fun j => f (2*j+1)) (m+1)]
    rw [show 2*m+1+1=2*(m+1) by omega,hz (m+1) le_rfl,add_zero]
    rw [show 2*(m+1)+1=2*m+3 by omega]

lemma imaginary_square {D : ℤ} (s : ℤ) (k : ℕ) :
    (⟨0,s⟩ : Zsqrtd D)^(2*k) = (((D*s^2)^k : ℤ) : Zsqrtd D) := by
  have h : (⟨0,s⟩ : Zsqrtd D)^2 = ((D*s^2:ℤ) : Zsqrtd D) := by
    ext <;> simp [sq]
    ring
  rw [pow_mul,h,Int.cast_pow]

lemma expansion (d : ℕ) (s : ℤ) (m : ℕ) :
    ((⟨2,s⟩ : Zsqrtd (-(2*(d:ℤ))))^(2*m+1)).re =
      (2:ℤ)^(m+1) * ∑ j ∈ range (m+1),
        ((2*m+1).choose (2*j+1):ℤ) * 2^j * (-(d:ℤ)*s^2)^(m-j) := by
  let D := -(2*(d:ℤ))
  let w : Zsqrtd D := ⟨0,s⟩
  let g := fun k : ℕ => (((2:ℤ):Zsqrtd D)^k * w^(2*m+1-k) *
    ((2*m+1).choose k:ℕ)).re
  have hz (i : ℕ) (hi : i ≤ m) : g (2*i) = 0 := by
    dsimp only [g,w]
    rw [show 2*m+1-2*i=2*(m-i)+1 by omega,pow_succ (⟨0,s⟩ : Zsqrtd D),
      imaginary_square,← Int.cast_pow]
    simp only [re_mul,im_mul,re_intCast,im_intCast,re_natCast,im_natCast]
    ring
  have first : (⟨2,s⟩ : Zsqrtd D) = ((2:ℤ):Zsqrtd D)+w := by ext <;> simp [w]
  change ((⟨2,s⟩ : Zsqrtd D)^(2*m+1)).re = _
  rw [first,add_pow,re_range]
  change ∑ i ∈ range (2*m+1+1), g i = _
  rw [just_odd g m hz,mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ m := Nat.le_of_lt_succ (mem_range.mp hj)
  dsimp only [g,w]
  rw [show 2*m+1-(2*j+1)=2*(m-j) by omega,imaginary_square,← Int.cast_pow]
  simp only [re_mul,im_mul,re_intCast,im_intCast,re_natCast,im_natCast,
    zero_mul,mul_zero,add_zero]
  rw [show D*s^2=2*(-(d:ℤ)*s^2) by unfold D;ring,mul_pow]
  have h : (2:ℤ)^(2*j+1)*2^(m-j) = 2^(m+1)*2^j := by
    rw [← pow_add,← pow_add,show 2*j+1+(m-j)=m+1+j by omega]
  rw [← mul_assoc,h]
  ring

lemma normalized_sign {d m a y : ℕ} [IsDomain (Zsqrtd (-(2*(d:ℤ))))]
    (b : Zsqrtd (-(2*(d:ℤ))))
    (hb : b^(2*m+1) = (((2:ℤ)^m:ℤ):Zsqrtd (-(2*(d:ℤ))))*⟨2,(y:ℤ)⟩)
    (hn : b.norm=2*(a:ℤ)) :
    let F := ∑ j ∈ range (m+1), ((2*m+1).choose (2*j+1):ℤ)*2^j*
      (2-(a:ℤ))^(m-j)
    F=1 ∨ F= -1 := by
  have hr := root_real b hb hn
  have he : ∃ s : ℤ, (2:ℤ)-a = -(d:ℤ)*s^2 ∧
      (((⟨2,s⟩ : Zsqrtd (-(2*(d:ℤ))))^(2*m+1)).re = 2^(m+1) ∨
       ((⟨2,s⟩ : Zsqrtd (-(2*(d:ℤ))))^(2*m+1)).re = -(2^(m+1))) := by
    have h := congrArg Zsqrtd.re hb
    rw [Zsqrtd.re_smul] at h
    change (b^(2*m+1)).re = (2:ℤ)^m*2 at h
    rw [← pow_succ] at h
    rw [Zsqrtd.norm_def] at hn
    rcases hr with hr|hr
    · refine ⟨b.im,?_,Or.inl ?_⟩
      · rw [hr] at hn;linarith only [hn]
      · rw [show (⟨2,b.im⟩ : Zsqrtd (-(2*(d:ℤ))))=b by ext <;> simp [hr],h]
    · refine ⟨-b.im,?_,Or.inr ?_⟩
      · rw [hr] at hn;linarith only [hn]
      · rw [show (⟨2,-b.im⟩ : Zsqrtd (-(2*(d:ℤ))))= -b by ext <;> simp [hr],
          (odd_two_mul_add_one m).neg_pow,re_neg,h]
  obtain ⟨s,hs,he⟩ := he
  rw [expansion] at he
  dsimp only
  rw [hs]
  rcases he with he|he
  · left
    apply mul_left_cancel₀ (show (2:ℤ)^(m+1) ≠ 0 by positivity)
    rw [mul_one]
    exact he
  · right
    apply mul_left_cancel₀ (show (2:ℤ)^(m+1) ≠ 0 by positivity)
    rw [mul_neg_one]
    exact he

end Expansion


section Order
open Zsqrtd

lemma associated_sign {d a m y : ℕ} [IsDomain (Zsqrtd (-(2*(d:ℤ))))]
    (hd : 0 < d)
    (hα : (⟨2,(y:ℤ)⟩ : Zsqrtd (-(2*(d:ℤ)))).norm = 2*(a:ℤ)^(2*m+1))
    (hex : ∃ b : Zsqrtd (-(2*(d:ℤ))), Associated (b^(2*m+1)) (2^m*⟨2,(y:ℤ)⟩)) :
    let F := ∑ j ∈ Finset.range (m+1), ((2*m+1).choose (2*j+1):ℤ)*2^j*
      (2-(a:ℤ))^(m-j)
    F=1 ∨ F= -1 := by
  let p := 2*m+1
  have hm : p=2*m+1 := rfl
  let D := -(2*(d:ℤ))
  let α : Zsqrtd D := ⟨2,y⟩
  have hD : D ≤ -2 := by unfold D;omega
  change α.norm=2*(a:ℤ)^p at hα
  let z : Zsqrtd D := 2^m*α
  have hzn : z.norm = (2*(a:ℤ))^p := by
    have h2 : (2:Zsqrtd D).norm=4 := by norm_num [Zsqrtd.norm_def]
    rw [show z=2^m*α from rfl,Zsqrtd.norm_mul,norm_pow_int,h2,hα,mul_pow]
    rw [show (4:ℤ)=2^2 by norm_num,← pow_mul,hm,pow_succ (2:ℤ)]
    ring
  change ∃ b : Zsqrtd D, Associated (b^p) z at hex
  obtain ⟨b,u,hu⟩ := hex
  have ho : Odd p := ⟨m,hm⟩
  have hn' : b.norm=2*(a:ℤ) := by
    apply (show Odd p from ho).pow_injective
    change b.norm^p = (2*(a:ℤ))^p
    rw [← norm_pow_int,← hzn]
    exact Zsqrtd.norm_eq_of_associated (by omega : D ≤ 0) ⟨u,hu⟩
  have he : ∃ v : Zsqrtd D, v^p=z ∧ v.norm=2*(a:ℤ) := by
    rcases sign_unit hD u with h|h
    · rw [h,mul_one] at hu
      exact ⟨b,hu,hn'⟩
    · rw [h,mul_neg_one] at hu
      exact ⟨-b,by rw [ho.neg_pow,hu],by rw [Zsqrtd.norm_neg,hn']⟩
  obtain ⟨v,hv,hv'⟩ := he
  refine normalized_sign (y:=y) v ?_ hv'
  change v^(2*m+1) = (((2:ℤ)^m:ℤ):Zsqrtd D)*α
  push_cast
  exact hv

/-- Neither a cube nor a fifth power can collapse at a large input. -/
lemma small_trace {a m : ℕ} (ha : 27 ≤ a) (hm : m=1 ∨ m=2) :
    let F := ∑ j ∈ Finset.range (m+1), ((2*m+1).choose (2*j+1):ℤ)*2^j*
      (2-(a:ℤ))^(m-j)
    ¬ (F=1 ∨ F= -1) := by
  have h : (27:ℤ) ≤ a := by exact_mod_cast ha
  dsimp only
  intro hF
  rcases hm with rfl|rfl
  · norm_num [Finset.sum_range_succ,Nat.choose] at hF
    omega
  · norm_num [Finset.sum_range_succ,Nat.choose] at hF
    rcases hF with hf|hf <;> nlinarith [sq_nonneg ((a:ℤ)-27)]

lemma two_nonprincipal {d : ℕ} [IsDomain (Zsqrtd (-(2*(d:ℤ))))]
    (hd : 1 < d) {P : Ideal (Zsqrtd (-(2*(d:ℤ))))}
    (hP : P^2 = Ideal.span {2}) :
    ¬ ∃ b, P = Ideal.span {b} := by
  rintro ⟨b,hb⟩
  rw [hb,Ideal.span_singleton_pow] at hP
  have h := Zsqrtd.norm_eq_of_associated (by omega : -(2*(d:ℤ)) ≤ 0)
    (Ideal.span_singleton_eq_span_singleton.mp hP)
  have h2 : (2:Zsqrtd (-(2*(d:ℤ)))).norm=4 := by norm_num [Zsqrtd.norm_def]
  rw [norm_pow_int,h2] at h
  have h' : b.norm^2 = 2^2 := by linarith
  have hn : b.norm = 2 := by
    have := Zsqrtd.norm_nonneg (by omega : -(2*(d:ℤ)) ≤ 0) b
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h' with h|h <;> omega
  rw [Zsqrtd.norm_def] at hn
  by_cases hi : b.im = 0
  · rw [hi] at hn
    have hr : b.re ≤ -2 ∨ b.re = -1 ∨ b.re = 0 ∨ b.re = 1 ∨ 2 ≤ b.re := by omega
    rcases hr with h|h|h|h|h <;> nlinarith
  have hx : 1 ≤ b.im^2 := by have := sq_pos_of_ne_zero hi;omega
  have hy : 2 ≤ (d:ℤ) := by omega
  nlinarith only [hn,sq_nonneg b.re,mul_le_mul_of_nonneg_left hx (show 0 ≤ (d:ℤ) by omega),hy]

lemma no_loss {d a e u k m : ℕ} [IsDomain (Zsqrtd (-(2*(d:ℤ))))]
    {P I : Ideal (Zsqrtd (-(2*(d:ℤ))))} (hd : 0 < d) (ha : 2 < a)
    (hP : P^2 = Ideal.span {2})
    (hs : P*I^e = Ideal.span {⟨2,(u:ℤ)⟩})
    (hα : (⟨2,(u:ℤ)⟩ : Zsqrtd (-(2*(d:ℤ)))).norm = 2*(a:ℤ)^e)
    (hk : 3 ≤ k) (hm : m=1 ∨ m=2) (he : e=k*(2*m+1)) :
    ¬ ∃ y, I^(2*k) = Ideal.span {y} := by
  intro hi
  have hx : (⟨2,(u:ℤ)⟩ : Zsqrtd (-(2*(d:ℤ)))) ≠ 0 := by
    intro h
    have := congrArg Zsqrtd.re h
    norm_num at this
  have hh := principal_descent hx hP hs he hi
  have hn : (⟨2,(u:ℤ)⟩ : Zsqrtd (-(2*(d:ℤ)))).norm = 2*((a^k:ℕ):ℤ)^(2*m+1) := by
    rw [hα,he,pow_mul, Nat.cast_pow]
  have hbound : 27 ≤ a^k := by
    calc 27 = (3:ℕ)^3 := by norm_num
         _ ≤ a^3 := Nat.pow_le_pow_left ha _
         _ ≤ a^k := Nat.pow_le_pow_right (by omega) hk
  exact small_trace hbound hm (associated_sign hd hn hh)

/-- List the possible drops in order by a prime factor, using
only arithmetic bounded by 50. -/
lemma drop_order {o e : ℕ} (he : e=9 ∨ e=15 ∨ e=25) (ho : o ∣ 2*e) (hne : o ≠ 2*e) :
    o ∣ e ∨ ∃ k m : ℕ, 3 ≤ k ∧ (m=1 ∨ m=2) ∧ e=k*(2*m+1) ∧ o ∣ 2*k := by
  have hl : o ≤ 2*e := Nat.le_of_dvd (by omega) ho
  have h : ∀ n : Fin 51,
      (↑n ∣ (18:ℕ) → n.val ≠ 18 → n.val ∣ 9 ∨ n.val ∣ 6) ∧
      (↑n ∣ (30:ℕ) → n.val ≠ 30 → n.val ∣ 15 ∨ n.val ∣ 6 ∨ n.val ∣ 10) ∧
      (↑n ∣ (50:ℕ) → n.val ≠ 50 → n.val ∣ 25 ∨ n.val ∣ 10) := by decide +kernel
  obtain ⟨h₉,h₁₅,h₂₅⟩ := h ⟨o,by omega⟩
  rcases he with rfl|rfl|rfl
  · rcases h₉ ho hne with h|h
    · exact .inl h
    exact .inr ⟨3,1,le_rfl,.inl rfl,rfl,h⟩
  · rcases h₁₅ ho hne with h|h|h
    · exact .inl h
    · exact .inr ⟨3,2,le_rfl,.inr rfl,rfl,h⟩
    exact .inr ⟨5,1,by decide,.inl rfl,rfl,h⟩
  · rcases h₂₅ ho hne with h|h
    · exact .inl h
    exact .inr ⟨5,2,by decide,.inr rfl,rfl,h⟩

/-- A single point forces an element of order 2e. The certificate
identifies it by its principal powers for future use. -/
theorem full_order {d a e u : ℕ} [IsDomain (Zsqrtd (-(2*(d:ℤ))))]
    (hd : 0 < d) (ha : 2 < a) (ho : Odd a)
    (he : e=9 ∨ e=15 ∨ e=25) (hs : d*u^2+2=a^e) :
    1 < d ∧ ∃ g : ClassGroup (Zsqrtd (-(2*(d:ℤ)))), orderOf g = 2*e ∧
      ∀ k : ℕ, orderOf g ∣ k ↔ ∃ b : Zsqrtd (-(2*(d:ℤ))), b ≠ 0 ∧
        (Ideal.span {(a:Zsqrtd (-(2*(d:ℤ)))),⟨2,(u:ℤ)⟩})^k = Ideal.span {b} := by
  let D := -(2*(d:ℤ))
  let α : Zsqrtd D := ⟨2,u⟩
  let I : Ideal (Zsqrtd D) := Ideal.span {(a:Zsqrtd D),α}
  let P : Ideal (Zsqrtd D) := Ideal.span {2,α}
  have hα : α.norm = 2*(a:ℤ)^e := by
    have h : (d:ℤ)*u^2+2=(a:ℤ)^e := by exact_mod_cast hs
    dsimp only [α,Zsqrtd.norm_def,D]
    linarith only [h]
  have hco : IsCoprime (a : Zsqrtd D) 2 := by
    have h := (ho.coprime_two_right.isCoprime).map (Int.castRingHom (Zsqrtd D))
    simpa using h
  have hs' : α + star α = 4 := by ext <;> norm_num [α]
  have hn : α * star α = 2*(a:Zsqrtd D)^e := by
    rw [← Zsqrtd.norm_eq_mul_conj,hα]
    push_cast
    rfl
  have hP : P^2 = Ideal.span {2} := above_two hco.pow_left hs' hn
  have hI : P*I^e = Ideal.span {α} := by
    unfold I
    rw [odd_part hco hs' hn e (by omega) le_rfl]
    exact strand hco.pow_left hn
  have hx : α ≠ 0 := by intro h;have := congrArg Zsqrtd.re h;norm_num [α] at this
  have h₂ : (2:Zsqrtd D) ≠ 0 := by intro h;have := congrArg Zsqrtd.re h;norm_num at this
  have hd' : 1 < d := by
    by_contra! hh
    have heq : d = 1 := by omega
    have hj (k : ℕ) : ∃ b, I^(2*k) = Ideal.span {b} := by
      have hp : ∀ J : Ideal (Zsqrtd (-(2*(d:ℤ)))), ∃ b, J = Ideal.span {b} := by
        rw [heq]
        exact principal_two
      exact hp _
    rcases he with h|h|h
    · exact no_loss hd ha hP hI hα (k:=3) (m:=1) le_rfl (.inl rfl) h (hj 3)
    · exact no_loss hd ha hP hI hα (k:=3) (m:=2) le_rfl (.inr rfl) h (hj 3)
    · exact no_loss hd ha hP hI hα (k:=5) (m:=2) (by decide) (.inr rfl) h (hj 5)
  obtain ⟨g,hg,hk⟩ := order_witness (by omega : 2*e ≠ 0) (double_strand hx h₂ hP hI)
  refine ⟨hd',g,?_,hk⟩
  by_contra hne
  rcases drop_order he hg hne with h|⟨k,m,hl,hm,he',h⟩
  · obtain ⟨b,_,hb⟩ := (hk e).mp h
    exact two_nonprincipal hd' hP (principal_cancel hx ((mul_comm (I^e) P).trans hI) ⟨b,hb⟩)
  · obtain ⟨b,_,hb⟩ := (hk (2*k)).mp h
    exact no_loss hd ha hP hI hα hl hm he' ⟨b,hb⟩

end Order

section Gauss

open Zsqrtd

abbrev Quad (d : ℕ) := Zsqrtd (-(2*(d:ℤ)))

def lattice (d c : ℕ) (b : ℤ) : Ideal (Quad d) :=
  Ideal.span {(c:Quad d),⟨b,1⟩}

def conjugate {d : ℕ} (J : Ideal (Quad d)) : Ideal (Quad d) :=
  Ideal.map (starRingEnd (Quad d)) J

def represents {d : ℕ} (I : Ideal (Quad d)) (c : ℕ) (b : ℤ) : Prop :=
  (∃ w : Quad d, w ≠ 0 ∧ I * lattice d c b = Ideal.span {w}) ∧
  lattice d c b * conjugate (lattice d c b) = Ideal.span {(c:Quad d)}

variable {d : ℕ}

lemma conj_mul (I J : Ideal (Quad d)) :
    conjugate (I*J) = conjugate I * conjugate J := Ideal.map_mul _ _ _

lemma conj_pow (I : Ideal (Quad d)) (m : ℕ) :
    conjugate (I^m) = conjugate I ^ m := by
  unfold conjugate
  rw [Ideal.map_pow]

lemma conj_one (x : Quad d) :
    conjugate (Ideal.span {x}) = Ideal.span {star x} := by
  unfold conjugate
  rw [Ideal.map_span,Set.image_singleton,starRingEnd_apply]

lemma conj_pair (c : ℕ) (x : Quad d) :
    conjugate (Ideal.span {(c:Quad d),x}) = Ideal.span {(c:Quad d),star x} := by
  unfold conjugate
  rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,map_natCast,starRingEnd_apply]

lemma conj_lattice (d c : ℕ) (b : ℤ) :
    conjugate (lattice d c b) = lattice d c (-b) := by
  unfold lattice
  rw [conj_pair,show star (⟨b,1⟩ : Quad d) = -(⟨-b,1⟩ : Quad d) by
    ext <;> simp,Ideal.span_pair_neg]

lemma nonzero_scalar {a : ℕ} (ha : 0 < a) : (a:Quad d) ≠ 0 := by
  intro h
  have hh := congrArg Zsqrtd.re h
  simp at hh
  omega

lemma nonzero_second (d : ℕ) (b : ℤ) : (⟨b,1⟩ : Quad d) ≠ 0 := by
  intro h
  have hh := congrArg Zsqrtd.im h
  norm_num at hh

lemma norm_pair {c k : ℕ} {b : ℤ} (hn : b^2+2*(d:ℤ)=(c:ℤ)*k) :
    (⟨b,1⟩ : Quad d) * ⟨-b,1⟩ = -((k:Quad d)*c) := by
  ext <;> simp
  linarith

lemma lattice_shift (d c : ℕ) (b t : ℤ) :
    lattice d c (b+c*t) = lattice d c b := by
  unfold lattice
  have h : (⟨b+(c:ℤ)*t,1⟩ : Quad d) = ⟨b,1⟩ + (c:Quad d)*(t:ℤ) := by
    ext <;> simp
  rw [h,Ideal.span_pair_add_left_mul]

lemma lattice_step {c k : ℕ} {b : ℤ} (hn : b^2+2*(d:ℤ)=(c:ℤ)*k) :
    Ideal.span {(⟨b,1⟩ : Quad d)} * lattice d k (-b) =
      Ideal.span {(k:Quad d)} * lattice d c b := by
  unfold lattice
  rw [Ideal.span_insert,Ideal.span_insert,Ideal.mul_sup,Ideal.mul_sup]
  simp only [Ideal.span_singleton_mul_span_singleton,norm_pair hn,Ideal.span_singleton_neg]
  rw [mul_comm (⟨b,1⟩ : Quad d) (k:Quad d),sup_comm]

lemma shift_rep {I : Ideal (Quad d)} {c : ℕ} {b : ℤ}
    (hi : represents I c b) (t : ℤ) : represents I c (b+c*t) := by
  unfold represents
  rw [lattice_shift]
  exact hi

lemma swap_rep [IsDomain (Quad d)] {I : Ideal (Quad d)} {c k : ℕ} {b : ℤ}
    (hi : represents I c b) (hk : 0 < k) (hn : b^2+2*(d:ℤ)=(c:ℤ)*k) :
    represents I k (-b) := by
  obtain ⟨⟨w,hw,hI⟩,hN⟩ := hi
  let q : Quad d := ⟨b,1⟩
  have hq : q ≠ 0 := nonzero_second d b
  have h₁ : Ideal.span {q} * lattice d k (-b) =
      Ideal.span {(k:Quad d)} * lattice d c b := lattice_step hn
  have h₂ : Ideal.span {star q} * conjugate (lattice d k (-b)) =
      Ideal.span {(k:Quad d)} * conjugate (lattice d c b) := by
    have h := congrArg conjugate h₁
    rwa [conj_mul,conj_mul,conj_one,conj_one,star_natCast] at h
  have hh : Ideal.span {q} * (I*lattice d k (-b)) = Ideal.span {(k:Quad d)*w} := by
    rw [mul_left_comm _ I,h₁,mul_left_comm I,hI,Ideal.span_singleton_mul_span_singleton]
  have hnz : (k:Quad d)*w ≠ 0 := mul_ne_zero (nonzero_scalar hk) hw
  obtain ⟨u,hu⟩ := principal_cancel hnz hh ⟨q,rfl⟩
  have hu' : u ≠ 0 := by
    rw [hu,Ideal.span_singleton_mul_span_singleton] at hh
    intro e
    rw [e,mul_zero,Ideal.span_singleton_eq_bot.mpr rfl] at hh
    exact hnz (Ideal.span_singleton_eq_bot.mp hh.symm)
  refine ⟨⟨u,hu',hu⟩,?_⟩
  have hz : q*star q ≠ 0 := mul_ne_zero hq (star_ne_zero.mpr hq)
  apply (Ideal.span_singleton_mul_right_inj hz).mp
  rw [← Ideal.span_singleton_mul_span_singleton,mul_mul_mul_comm,h₁,h₂,mul_mul_mul_comm,hN]
  have hqq : q*star q = (k:Quad d)*c := by
    rw [← Zsqrtd.norm_eq_mul_conj]
    have H : q.norm=(k:ℤ)*c := by dsimp [q,Zsqrtd.norm_def];linarith
    rw [H];push_cast;rfl
  rw [Ideal.span_singleton_mul_span_singleton q (star q),hqq,
      ← Ideal.span_singleton_mul_span_singleton]
  ac_rfl

lemma reduce_small [IsDomain (Quad d)] {I : Ideal (Quad d)} (hd : 0 < d) (hu : d ≤ 600)
    {a : ℕ} {b : ℤ} (ha : 0 < a) (h : represents I a b)
    (hn : (a:ℤ) ∣ b^2+2*(d:ℤ)) :
    ∃ (c : ℕ) (r : ℤ), 0 < c ∧ c ≤ 40 ∧ 2*r.natAbs ≤ c ∧
      (c:ℤ)^2 ≤ r^2+2*(d:ℤ) ∧ (c:ℤ) ∣ r^2+2*(d:ℤ) ∧ represents I c r := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    let r := b.bmod a
    have hr : r = b+(a:ℤ)*(-(b.bdiv a)) := by
      unfold r
      rw [Int.bmod_eq_self_sub_mul_bdiv]
      ring
    have hh : represents I a r := by rw [hr];exact shift_rep h _
    have h0 : 2*r.natAbs ≤ a := by
      have h1 := Int.le_bmod (x:=b) ha
      have h2 := Int.bmod_lt (x:=b) ha
      unfold r
      omega
    have hx : (a:ℤ) ∣ r^2 + 2*(d:ℤ) := by
      obtain ⟨q,hq⟩ := hn
      refine ⟨q-2*b*(b.bdiv a)+a*(b.bdiv a)^2,?_⟩
      rw [hr]
      linear_combination hq
    by_cases hl : (a:ℤ)^2 ≤ r^2+2*(d:ℤ)
    · have hk : (2*r)^2 ≤ (a:ℤ)^2 := by
        have h₁ : 0 ≤ (a:ℤ)-2*r := by omega
        have h₂ : 0 ≤ (a:ℤ)+2*r := by omega
        nlinarith only [mul_nonneg h₁ h₂]
      have hb : a ≤ 40 := by
        by_contra! hlarge
        have hg : (41:ℤ) ≤ a := by omega
        have hD : (d:ℤ) ≤ 600 := by omega
        nlinarith only [hl,hk,hD,hg]
      exact ⟨a,r,ha,hb,h0,hl,hx,hh⟩
    obtain ⟨q,hq⟩ := hx
    have hm : (0:ℤ) < a := by omega
    have hqpos : 0 < q := by
      by_contra! hq'
      have hD : (0:ℤ) < d := by omega
      nlinarith only [hq,sq_nonneg r,hD,mul_nonpos_of_nonneg_of_nonpos hm.le hq']
    have hqsmall : q < (a:ℤ) := by
      apply (mul_lt_mul_iff_right₀ hm).mp
      rw [← hq,← sq]
      exact lt_of_not_ge hl
    let k := q.toNat
    have hk : (k:ℤ) = q := by unfold k;omega
    have hstep : r^2+2*(d:ℤ)=(a:ℤ)*k := by rw [hk,hq]
    refine ih k (by omega) (by omega) (swap_rep hh (by omega : 0 < k) hstep) ?_
    exact ⟨a,by rw [neg_sq,hstep,mul_comm]⟩

lemma initial_rep {a u e : ℕ} (ha : Odd a) (he : 0 < e) (hs : d*u^2+2=a^e) :
    represents (Ideal.span {(a:Quad d),⟨2,(u:ℤ)⟩}) a ((d:ℤ)*u) ∧
      (a:ℤ) ∣ ((d:ℤ)*u)^2+2*(d:ℤ) := by
  let α : Quad d := ⟨2,u⟩
  let I : Ideal (Quad d) := Ideal.span {(a:Quad d),α}
  let r : Quad d := ⟨(d:ℤ)*u,1⟩
  have h : (d:ℤ)*u^2+2=(a:ℤ)^e := by exact_mod_cast hs
  have hco : IsCoprime (a:Quad d) 2 := by
    have hh := (ha.coprime_two_right.isCoprime).map (Int.castRingHom (Quad d))
    simpa using hh
  have ht : α + star α = 4 := by ext <;> norm_num [α]
  have hn : α * star α = 2*(a:Quad d)^e := by
    have hh : α.norm=2*(a:ℤ)^e := by dsimp [α,Zsqrtd.norm_def];linarith
    rw [← Zsqrtd.norm_eq_mul_conj,hh]
    push_cast
    rfl
  have hp : (a:Quad d) ∣ (a:Quad d)^e := dvd_pow_self _ he.ne'
  have hprod : I * conjugate I = Ideal.span {(a:Quad d)} := by
    change I * conjugate (Ideal.span {(a:Quad d),α}) = _
    rw [conj_pair]
    refine le_antisymm ?_ ?_
    · rw [Ideal.mul_le]
      intro x hx y hy
      obtain ⟨i,j,rfl⟩ := Ideal.mem_span_pair.mp hx
      obtain ⟨l,m,rfl⟩ := Ideal.mem_span_pair.mp hy
      apply Ideal.mem_span_singleton.mpr
      obtain ⟨v,hv⟩ := hp
      refine ⟨i*l*a+i*m*star α+j*l*α+2*j*m*v,?_⟩
      rw [hv] at hn
      linear_combination (j*m)*hn
    let J : Ideal (Quad d) := Ideal.span {(a:Quad d),star α}
    apply (Ideal.span_singleton_le_iff_mem (I*J)).mpr
    have hm : α*a ∈ I*J := Ideal.mul_mem_mul (mem_second _ _) (mem_first _ _)
    have hu : star α*a ∈ I*J := by
      rw [mul_comm (star α) (a:Quad d)]
      exact Ideal.mul_mem_mul (mem_first _ _) (mem_second _ _)
    have hf := (I*J).add_mem hm hu
    rw [← add_mul,ht] at hf
    have h4 : IsCoprime (a:Quad d) 4 := by
      convert (show IsCoprime (a:Quad d) ((2:Quad d)^2) from hco.pow_right) using 1
      norm_num
    exact combine h4 (Ideal.mul_mem_mul (mem_first _ _) (mem_first _ _)) hf
  have heq : lattice d a ((d:ℤ)*u) = conjugate I := by
    change Ideal.span {(a:Quad d),r} = conjugate (Ideal.span {(a:Quad d),α})
    rw [conj_pair]
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro x (rfl|rfl)
      · exact mem_first _ _
      let J : Ideal (Quad d) := Ideal.span {(a:Quad d),star α}
      have hu : 2*r ∈ J := by
        rw [show 2*r=(⟨0,1⟩ : Quad d)*star α by ext <;> simp [r,α];ring]
        exact J.mul_mem_left _ (mem_second _ _)
      exact combine hco (J.mul_mem_right r (mem_first _ _)) hu
    · rintro x (rfl|rfl)
      · exact mem_first _ _
      let J : Ideal (Quad d) := Ideal.span {(a:Quad d),r}
      have hp' : (a:Quad d)^e ∈ J :=
        (Ideal.span_singleton_le_iff_mem J).mpr (mem_first _ _) (Ideal.mem_span_singleton.mpr hp)
      have hi : star α = (a:Quad d)^e - (u:Quad d)*r := by
        rw [show (a:Quad d)^e=(((a:ℤ)^e:ℤ):Quad d) by push_cast;rfl]
        ext
        · rw [re_sub,re_intCast]
          simp [α,r]
          linarith
        · rw [im_sub,im_intCast]
          simp [α,r]
      rw [hi]
      exact J.sub_mem hp' (J.mul_mem_left _ (mem_second _ _))
  constructor
  · unfold represents
    rw [heq]
    have heq' : conjugate (conjugate I) = I := by
      change conjugate (conjugate (Ideal.span {(a:Quad d),α})) = _
      rw [conj_pair,conj_pair,star_star]
    rw [heq',mul_comm (conjugate I) I]
    exact ⟨⟨_,nonzero_scalar ha.pos,hprod⟩,hprod⟩
  · have hh : (a:ℤ) ∣ (a:ℤ)^e := dvd_pow_self _ he.ne'
    rw [show ((d:ℤ)*u)^2+2*(d:ℤ)=(d:ℤ)*(a:ℤ)^e by rw [← h];ring]
    exact dvd_mul_of_dvd_right hh _

end Gauss

-- Credit: @kent234535
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/mo-69512.lean#L1265-L1301 (via LTS Wiki)
private lemma ideal_span_pair_pow_le {R : Type*} [CommRing R] (a b : R) (n : ℕ)
    (I : Ideal R) (h : ∀ i j : ℕ, i + j = n → a ^ i * b ^ j ∈ I) :
    Ideal.span ({a, b} : Set R) ^ n ≤ I := by
  induction n generalizing I with
  | zero =>
    rw [pow_zero]
    have h1 := h 0 0 rfl
    simp only [pow_zero, mul_one] at h1
    rw [Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
    exact h1
  | succ m ih =>
    rw [pow_succ, Ideal.mul_le]
    intro x hx y hy
    have hxa : x * a ∈ I := by
      have hle : Ideal.span ({a, b} : Set R) ^ m ≤ Submodule.colon I {a} := by
        apply ih
        intro i j hij
        rw [Submodule.mem_colon_singleton]
        have := h (i + 1) j (by omega)
        rw [pow_succ] at this
        simpa [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using this
      simpa [smul_eq_mul, mul_comm] using Submodule.mem_colon_singleton.mp (hle hx)
    have hxb : x * b ∈ I := by
      have hle : Ideal.span ({a, b} : Set R) ^ m ≤ Submodule.colon I {b} := by
        apply ih
        intro i j hij
        rw [Submodule.mem_colon_singleton]
        have := h i (j + 1) (by omega)
        rw [pow_succ] at this
        simpa [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using this
      simpa [smul_eq_mul, mul_comm] using Submodule.mem_colon_singleton.mp (hle hx)
    have hcolon : Ideal.span ({a, b} : Set R) ≤ Submodule.colon I {x} := by
      rw [Ideal.span_le]
      rintro z (rfl | rfl)
      · rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]; exact hxa
      · rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]; exact hxb
    simpa [smul_eq_mul, mul_comm] using Submodule.mem_colon_singleton.mp (hcolon hy)
section Certificate
open Zsqrtd

variable {d : ℕ}

lemma norm_sandwich [IsDomain (Quad d)] {J : Ideal (Quad d)} {x : Quad d}
    {n : Quad d} (hn : n ≠ 0) (hN : (x.norm : Quad d) = n)
    (hp : J * conjugate J = Ideal.span {n})
    (hc : Ideal.span {star x} * J ≤ Ideal.span {n}) :
    J = Ideal.span {x} := by
  have he : star x * x = n := by rw [mul_comm,← Zsqrtd.norm_eq_mul_conj,hN]
  have hz : star x ≠ 0 := fun h => hn (by rw [← he,h,zero_mul])
  have hle : J ≤ Ideal.span {x} := by
    apply (Ideal.span_singleton_mul_right_mono hz).mp
    rw [Ideal.span_singleton_mul_span_singleton,he]
    exact hc
  have hbar : conjugate J ≤ Ideal.span {star x} := by
    rw [← conj_one]
    exact Ideal.map_mono hle
  refine le_antisymm hle ((Ideal.span_singleton_mul_right_mono hz).mp ?_)
  rw [Ideal.span_singleton_mul_span_singleton,he,← hp,mul_comm J (conjugate J)]
  exact Ideal.mul_mono_left hbar

def chain (d c : ℕ) (b : ℤ) : ℕ → ℤ → ℤ → Bool
  | 0,_,_ => true
  | m+1,x,y =>
    let U := x*b - 2*(d:ℤ)*y
    let V := x + y*b
    (U % (c:ℤ) == 0) && (V % (c:ℤ) == 0) &&
      chain d c b m (U/(c:ℤ)) (V/(c:ℤ))

lemma chain_div {c n : ℕ} {b x y : ℤ} (h : chain d c b n x y = true)
    (j : ℕ) (hj : j ≤ n) :
    (c:Quad d)^j ∣ ⟨x,y⟩ * (⟨b,1⟩ : Quad d)^j := by
  induction n generalizing j x y with
  | zero =>
    have : j=0 := by omega
    simp [this]
  | succ n ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [chain,Bool.and_eq_true,beq_iff_eq] at h
      let U := x*b - 2*(d:ℤ)*y
      let V := x + y*b
      have hx : (c:ℤ) ∣ U := Int.dvd_of_emod_eq_zero h.1.1
      have hy : (c:ℤ) ∣ V := Int.dvd_of_emod_eq_zero h.1.2
      have he : (⟨x,y⟩ : Quad d) * ⟨b,1⟩ =
          (c:Quad d) * ⟨U/(c:ℤ),V/(c:ℤ)⟩ := by
        ext
        · simp only [re_mul,re_natCast,im_natCast,mul_zero,zero_mul,add_zero,Int.mul_ediv_cancel' hx]
          unfold U
          ring
        · simp only [im_mul,re_natCast,im_natCast,zero_mul,add_zero,Int.mul_ediv_cancel' hy]
          unfold V
          ring
      rw [pow_succ',pow_succ' (⟨b,1⟩ : Quad d),← mul_assoc,he,mul_assoc]
      exact mul_dvd_mul_left _ (ih h.2 j (by omega))

lemma chain_bound {c n : ℕ} {b x y : ℤ} (h : chain d c b n x (-y) = true) :
    Ideal.span {star (⟨x,y⟩ : Quad d)} * (lattice d c b)^n ≤
      Ideal.span {(c:Quad d)^n} := by
  let V : Ideal (Quad d) := Ideal.span {(c:Quad d)^n}
  let w := star (⟨x,y⟩ : Quad d)
  have hh : lattice d c b ^ n ≤ Submodule.colon V {w} := by
    unfold lattice
    apply ideal_span_pair_pow_le
    intro i j hij
    rw [Submodule.mem_colon_singleton,smul_eq_mul,mul_comm _ w,mul_left_comm]
    apply Ideal.mem_span_singleton.mpr
    rw [← hij,pow_add]
    exact mul_dvd_mul_left _ (chain_div h j (by omega))
  rw [Ideal.span_singleton_mul_le_iff]
  intro z hz
  simpa [w,smul_eq_mul,mul_comm] using Submodule.mem_colon_singleton.mp (hh hz)

lemma verify_power [IsDomain (Quad d)] {I : Ideal (Quad d)} {c n : ℕ} {b x y : ℤ}
    (hc : 0 < c) (hi : represents I c b)
    (hN : x*x + 2*(d:ℤ)*y*y = (c:ℤ)^n) (h : chain d c b n x (-y) = true) :
    ∃ w : Quad d, w ≠ 0 ∧ I^n = Ideal.span {w} := by
  let J := lattice d c b
  let z : Quad d := ⟨x,y⟩
  have hz : (z.norm:Quad d) = (c:Quad d)^n := by
    have h₁ : z.norm=(c:ℤ)^n := by dsimp [z,Zsqrtd.norm_def];linarith
    rw [h₁];push_cast;rfl
  have hJ : J ^ n = Ideal.span {z} := by
    apply norm_sandwich (pow_ne_zero n (nonzero_scalar hc)) hz _ (chain_bound h)
    rw [conj_pow,← mul_pow,show J * conjugate J = _ from hi.2,Ideal.span_singleton_pow]
  obtain ⟨η,hη,he⟩ := hi.1
  have hp : J^n * I^n = Ideal.span {η^n} := by
    rw [← mul_pow,mul_comm J I,show I*J = _ from he,Ideal.span_singleton_pow]
  obtain ⟨w,hw⟩ := principal_cancel (pow_ne_zero n hη) hp ⟨z,hJ⟩
  refine ⟨w,?_,hw⟩
  intro h0
  rw [hw,h0,Ideal.span_singleton_eq_bot.mpr rfl,Ideal.mul_bot] at hp
  exact (pow_ne_zero n hη) (Ideal.span_singleton_eq_bot.mp hp.symm)

end Certificate

section Trace
open Zsqrtd

variable {d c e : ℕ} {b : ℤ}

lemma fixed_two (d u : ℕ) :
    conjugate (Ideal.span {(2:Quad d),⟨2,(u:ℤ)⟩}) =
      Ideal.span {(2:Quad d),⟨2,(u:ℤ)⟩} := by
  let α : Quad d := ⟨2,u⟩
  have h : conjugate (Ideal.span {(2:Quad d),α}) = Ideal.span {(2:Quad d),star α} := by
    simpa only [Nat.cast_ofNat] using conj_pair 2 α
  have he : star α = -(α-2*2) := by ext <;> norm_num [α]
  rw [he,Ideal.span_pair_neg,Ideal.span_pair_sub_left_mul] at h
  exact h

lemma even_multiple {x y : ℤ} (hx : 2 ∣ x) (u : ℕ) :
    Ideal.span {star (⟨x,y⟩ : Quad d)} * Ideal.span {(2:Quad d),⟨2,(u:ℤ)⟩} ≤
      Ideal.span {(2:Quad d)} := by
  obtain ⟨k,rfl⟩ := hx
  rw [Ideal.span_insert,Ideal.mul_sup,Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_mul_span_singleton,sup_le_iff]
  constructor
  · exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr
      (dvd_mul_left _ _))
  · rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton]
    refine ⟨⟨2*k+d*y*u,k*u-y⟩,?_⟩
    ext <;> simp <;> ring

lemma verify_ram [IsDomain (Quad d)] {I : Ideal (Quad d)} {x y : ℤ} {u : ℕ}
    (hc : Odd c) (hi : represents I c b) (hx : 2 ∣ x)
    (hN : x*x+2*(d:ℤ)*y*y=2*(c:ℤ)^e) (h : chain d c b e x (-y) = true)
    (hP : Ideal.span {(2:Quad d),⟨2,(u:ℤ)⟩} ^ 2 = Ideal.span {2}) :
    Ideal.span {(2:Quad d),⟨2,(u:ℤ)⟩} * lattice d c b ^ e =
      Ideal.span {(⟨x,y⟩ : Quad d)} := by
  let P : Ideal (Quad d) := Ideal.span {(2:Quad d),⟨2,(u:ℤ)⟩}
  let J := lattice d c b
  let z : Quad d := ⟨x,y⟩
  have hco : IsCoprime (c:Quad d) 2 := by
    have h' := (hc.coprime_two_right.isCoprime).map (Int.castRingHom (Quad d))
    simpa using h'
  have hnz : (2:Quad d)*(c:Quad d)^e ≠ 0 :=
    mul_ne_zero (by simp)
      (pow_ne_zero e (nonzero_scalar hc.pos))
  have hz : (z.norm:Quad d) = 2*(c:Quad d)^e := by
    have h₁ : z.norm=2*(c:ℤ)^e := by dsimp [z,Zsqrtd.norm_def];linarith
    rw [h₁];push_cast;rfl
  change P * J^e = Ideal.span {z}
  apply norm_sandwich hnz hz
  · have hf : conjugate P=P := fixed_two _ _
    rw [conj_mul,hf,conj_pow,mul_mul_mul_comm,← sq,← mul_pow,show P^2=_ from hP,
      show J * conjugate J = _ from hi.2,Ideal.span_singleton_pow,
      Ideal.span_singleton_mul_span_singleton]
  · have h2 : Ideal.span {star z} * (P*J^e) ≤ Ideal.span {(2:Quad d)} := by
      rw [← mul_assoc]
      exact Ideal.mul_le_left.trans (even_multiple hx u)
    have hC : Ideal.span {star z} * (P*J^e) ≤ Ideal.span {(c:Quad d)^e} := by
      rw [mul_comm P,← mul_assoc]
      exact Ideal.mul_le_left.trans (chain_bound h)
    intro w hw
    apply Ideal.mem_span_singleton.mpr
    exact (show IsCoprime (2:Quad d) ((c:Quad d)^e) from hco.symm.pow_right).mul_dvd
      (Ideal.mem_span_singleton.mp (h2 hw)) (Ideal.mem_span_singleton.mp (hC hw))

end Trace

section PowerTrace
open Zsqrtd

lemma real_identity {d c e u : ℕ} [IsDomain (Quad d)] {b : ℤ}
    {I : Ideal (Quad d)} (hd : 0 < d) (he : Odd e) (hi : represents I c b)
    (hp : (Ideal.span {(2:Quad d),⟨2,(u:ℤ)⟩})^2 = Ideal.span {2})
    (ha : Ideal.span {(2:Quad d),⟨2,(u:ℤ)⟩} * I^e = Ideal.span {⟨2,(u:ℤ)⟩})
    {δ : Quad d}
    (hj : Ideal.span {(2:Quad d),⟨2,(u:ℤ)⟩} * (lattice d c b)^e = Ideal.span {δ}) :
    ∃ η : Quad d, (star δ * η^e).re = δ.norm := by
  let P : Ideal (Quad d) := Ideal.span {(2:Quad d),⟨2,(u:ℤ)⟩}
  let J := lattice d c b
  let α : Quad d := ⟨2,u⟩
  obtain ⟨w,_,hw⟩ := hi.1
  have hh : Ideal.span {α*δ} = Ideal.span {2*w^e} := by
    rw [← Ideal.span_singleton_mul_span_singleton,← show P * I^e = Ideal.span {α} from ha,
      ← show P * J^e = Ideal.span {δ} from hj,mul_mul_mul_comm,← sq,← mul_pow,
      show P^2=_ from hp,show I*J = _ from hw,Ideal.span_singleton_pow,
      Ideal.span_singleton_mul_span_singleton]
  obtain ⟨v,hv⟩ := Ideal.span_singleton_eq_span_singleton.mp hh.symm
  have ht : ∃ η : Quad d, 2*η^e = α*δ := by
    rcases sign_unit (by omega : -(2*(d:ℤ)) ≤ -2) v with h|h
    · rw [h,mul_one] at hv
      exact ⟨w,hv⟩
    · rw [h,mul_neg_one] at hv
      exact ⟨-w,by rw [he.neg_pow,mul_neg,hv]⟩
  obtain ⟨η,hη⟩ := ht
  have hh' : (2:Quad d)*(star δ*η^e) = α*(δ.norm:Quad d) := by
    rw [Zsqrtd.norm_eq_mul_conj,← mul_assoc α δ (star δ),← hη]
    ring
  have hh'' := congrArg Zsqrtd.re hh'
  refine ⟨η,?_⟩
  rw [Zsqrtd.re_mul,Zsqrtd.re_mul α,Zsqrtd.im_intCast,Zsqrtd.re_intCast,
    Zsqrtd.re_ofNat,Zsqrtd.im_ofNat,show α.re=2 from rfl] at hh''
  norm_num only [Nat.cast_ofNat,mul_zero,zero_mul,add_zero] at hh''
  linarith only [hh'']

end PowerTrace
end OMA.SmallOddOrders

namespace OMA.SmallOddOrders

section Finite

abbrev Record := ℕ × ℕ × ℕ × ℤ × ℤ

set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 800000 in
def gate (d c b n : ℕ) : Bool := decide (
    (18 ∣ n → d=313 ∨
    d=559 ∨
    d=571 ∨
    (d=443 ∧
      ((c=5 ∧ b=2) ∨ (c=11 ∧ b=4) ∨ (c=19 ∧ b=8))) ∨
    (d=457 ∧
      ((c=5 ∧ b=1) ∨ (c=6 ∧ b=2) ∨ (c=10 ∧ b=4) ∨ (c=13 ∧ b=3) ∨ (c=15 ∧ b=4) ∨ (c=18 ∧ b=2) ∨ (c=25 ∧ b=6) ∨ (c=26 ∧ b=10) ∨ (c=30 ∧ b=4))) ∨
    (d=461 ∧
      ((c=7 ∧ b=3) ∨ (c=13 ∧ b=1) ∨ (c=31 ∧ b=15))) ∨
    (d=509 ∧
      ((c=7 ∧ b=2) ∨ (c=13 ∧ b=3) ∨ (c=22 ∧ b=4))) ∨
    (d=535 ∧
      ((c=3 ∧ b=1) ∨ (c=6 ∧ b=2) ∨ (c=7 ∧ b=1) ∨ (c=13 ∧ b=3) ∨ (c=15 ∧ b=5) ∨ (c=18 ∧ b=8) ∨ (c=21 ∧ b=1) ∨ (c=26 ∧ b=10) ∨ (c=35 ∧ b=15))) ∨
    (d=583 ∧
      ((c=3 ∧ b=1) ∨ (c=5 ∧ b=2) ∨ (c=6 ∧ b=2) ∨ (c=10 ∧ b=2) ∨ (c=13 ∧ b=2) ∨ (c=18 ∧ b=2) ∨ (c=26 ∧ b=2) ∨ (c=30 ∧ b=8) ∨ (c=33 ∧ b=11)))) ∧
    (30 ∣ n → (d=587 ∧
      ((c=5 ∧ b=1) ∨ (c=11 ∧ b=5) ∨ (c=34 ∧ b=4) ∨ (c=35 ∧ b=11)))) ∧
    ¬ 50 ∣ n)

def correct (d : ℕ) (r : Record) : Bool :=
  let (c,b,n,x,y) := r
  (x*x + 2*(d:ℤ)*y*y == (c:ℤ)^n) &&
    chain d c (b:ℤ) n x (-y) && chain d c (-(b:ℤ)) n x y && gate d c b n

def covers (d : ℕ) (t : List Record) : Bool :=
  t.all (correct d) &&
    (List.range 41).all fun c =>
      (List.range (c/2+1)).all fun b =>
        !(decide (0 < c ∧ c^2 ≤ b^2+2*d ∧ c ∣ b^2+2*d)) ||
          t.any fun r => (r.1 == c && r.2.1 == b)

def covered (d : ℕ) : Prop := ∃ t : List Record, covers d t = true

lemma read_table {d c : ℕ} {b : ℤ} (ht : covered d) (hc : 0 < c) (hu : c ≤ 40)
    (hb : 2*b.natAbs ≤ c) (hn : (c:ℤ)^2 ≤ b^2+2*(d:ℤ))
    (hm : (c:ℤ) ∣ b^2+2*(d:ℤ)) :
    ∃ (n : ℕ) (x y : ℤ), x*x + 2*(d:ℤ)*y*y = (c:ℤ)^n ∧
      chain d c b n x (-y) = true ∧ gate d c b.natAbs n = true := by
  obtain ⟨t,ht⟩ := ht
  unfold covers at ht
  simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range] at ht
  obtain ⟨hv,hw⟩ := ht
  have hi := hw c (by omega)
  have hj := hi b.natAbs (by omega)
  have hz : ((b.natAbs:ℕ):ℤ)^2 = b^2 := by rw [Int.natCast_natAbs,sq_abs]
  have hn' : c^2 ≤ b.natAbs^2+2*d := by
    have h : (c:ℤ)^2 ≤ (b.natAbs:ℤ)^2+2*(d:ℤ) := by rw [hz]; exact hn
    exact_mod_cast h
  have hm' : c ∣ b.natAbs^2+2*d := by
    have h : (c:ℤ) ∣ (b.natAbs:ℤ)^2+2*(d:ℤ) := by rw [hz]; exact hm
    exact_mod_cast h
  simp only [hc,hn',hm',and_self,decide_true,Bool.not_true,Bool.false_or] at hj
  rw [List.any_eq_true] at hj
  obtain ⟨⟨c',b',n,x,y⟩,hr,he⟩ := hj
  simp only [Bool.and_eq_true,beq_iff_eq] at he
  obtain ⟨rfl,rfl⟩ := he
  have hr' := hv _ hr
  simp only [correct,Bool.and_eq_true,beq_iff_eq] at hr'
  obtain ⟨⟨⟨hx,h₁⟩,h₂⟩,hg⟩ := hr'
  rcases le_or_gt 0 b with h|h
  · exact ⟨n,x,y,hx,by simpa only [Int.natCast_natAbs,abs_of_nonneg h] using h₁,hg⟩
  · refine ⟨n,x,-y,?_,?_,hg⟩
    · rw [show 2*(d:ℤ)*(-y)*(-y)=2*(d:ℤ)*y*y by ring,hx]
    · simpa only [Int.natCast_natAbs,abs_of_neg h,neg_neg] using h₂

end Finite

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_301 : covered 301 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,12,643,-14),
    (6,2,12,41152,896),
    (7,0,2,7,0),
    (9,1,6,643,-14),
    (11,5,3,27,1),
    (13,3,4,83,6),
    (14,0,2,14,0),
    (18,8,6,-5144,-112),
    (19,5,12,42769187,798786),
    (21,7,12,75648307,-1647086),
    (22,6,6,1016,-432),
    (26,10,4,332,-24)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_303 : covered 303 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (5,2,6,-77,4),
    (6,0,2,6,0),
    (10,2,6,-616,32),
    (15,3,6,-2079,-108),
    (25,12,3,-77,4)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_305 : covered 305 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,0,2,5,0),
    (10,0,2,10,0),
    (13,1,6,-1707,-56),
    (17,6,6,-4303,96),
    (19,6,3,-37,-3),
    (26,12,6,-13656,448)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_307 : covered 307 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,34,-127885763,-724640),
    (5,1,34,262431458111,28910913906),
    (6,2,17,-286720,-165632),
    (7,3,17,11863001,386877),
    (9,4,17,-127885763,-724640),
    (10,4,17,259227136,-7309056),
    (13,6,34,3986685892418645783,-309817722952017390),
    (14,4,34,-6400386199033610240,1203115717526028288),
    (15,1,17,-6238115939,311589481),
    (15,4,17,5103997219,343566601),
    (17,7,17,-15852395079,-968512268),
    (18,4,34,-2101392841967897018368,-24293183140743086080),
    (21,4,34,-10328821544773808649425,1138484158766486241502),
    (21,10,34,-2160776119991863777745,-1209254054018984339102),
    (25,6,17,262431458111,28910913906),
    (27,13,34,-1967845811827870001088347,-35320324483156454816480)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_309 : covered 309 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (6,0,2,6,0),
    (11,3,6,-317,52),
    (19,3,3,79,1),
    (22,8,6,2536,416),
    (23,7,6,-11549,154)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_311 : covered 311 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (7,1,6,-279,8),
    (11,4,12,-1543077,-34894),
    (14,6,3,-16,2),
    (19,9,4,-261,-10),
    (22,4,12,-98756928,-2233216)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_313 : covered 313 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,18,4033,-770),
    (5,2,12,-15049,168),
    (6,2,9,2464,80),
    (7,2,36,-545741171606305,61320628828524),
    (9,2,9,4033,770),
    (10,2,12,-963136,10752),
    (11,1,18,-921992455,-86739366),
    (14,2,36,-143062773689563217920,16074834923624595456),
    (15,2,36,-494205904216083830191,55667958636096196012),
    (15,7,36,-1358687662178868564271,23241070486881273572),
    (18,2,18,-181703839232,3179939840),
    (19,1,3,35,-3),
    (21,2,36,44734714734058215968825,25151597219106319251064),
    (21,5,4,-185,-16),
    (22,10,9,606304,36624),
    (23,8,36,1695049366636274345565695,110555688848676274542444),
    (25,7,6,-15049,168)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_317 : covered 317 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,1,14,72419,1164),
    (10,4,7,3104,-24),
    (11,2,7,-4315,37),
    (13,4,14,-8402133,2469620),
    (22,2,14,2272163712,-40871680),
    (25,4,7,72419,-1164)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_319 : covered 319 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,10,-221,4),
    (6,2,10,7072,128),
    (9,1,5,-221,4),
    (11,0,2,11,0),
    (13,5,10,-130349,-13764),
    (17,5,10,1276307,-24630),
    (18,8,10,-1236256,-56576),
    (22,0,2,22,0),
    (23,11,5,1629,77),
    (26,8,10,-4171168,440448)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_321 : covered 321 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (6,0,2,6,0),
    (7,3,8,1973,-54),
    (14,4,8,31568,864),
    (17,2,4,-139,-10),
    (19,2,4,-67,14),
    (21,3,8,159813,-4374),
    (23,5,8,207509,-7410)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_323 : covered 323 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,2,8,-591,-8),
    (10,2,8,-9456,-128),
    (11,5,8,-4815,544),
    (13,2,4,-135,4),
    (17,0,2,17,0),
    (19,0,2,19,0),
    (22,6,8,-77040,-8704),
    (25,2,4,-591,-8)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_327 : covered 327 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (5,1,14,-47879,-2414),
    (6,0,2,6,0),
    (7,2,7,-523,29),
    (10,4,14,-6128512,308992),
    (13,3,14,53764955,-1265096),
    (14,2,14,-35390080,-3882752),
    (15,6,7,5751,-459),
    (17,3,14,188626573,-14249730),
    (19,7,14,178892561,-34246010),
    (21,9,14,-604672695,-66340458),
    (23,6,14,-1851519703,111733020),
    (25,11,7,-47879,-2414),
    (26,10,14,6881914240,161932288)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_329 : covered 329 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (7,0,2,7,0),
    (14,0,2,14,0),
    (19,8,4,-297,8),
    (23,3,4,-129,-20)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_331 : covered 331 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,22,-173051,-1472),
    (6,2,11,-2048,-736),
    (9,2,11,-173051,1472),
    (11,3,22,-284678041027,-738621996),
    (13,1,22,323136418799,-68512703442),
    (17,1,11,5779719,36184),
    (18,2,22,-58393062590464,1043378470912),
    (22,8,11,805504,938976),
    (26,12,11,46540992,1507424),
    (27,11,22,4437618709015427,-130132947218240)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_335 : covered 335 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,0,2,5,0),
    (7,3,6,-327,-4),
    (10,0,2,10,0),
    (11,1,6,-1081,30),
    (14,4,3,8,2),
    (22,10,6,-8648,-240)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_337 : covered 337 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,12,55,28),
    (5,1,8,-49,-24),
    (6,2,12,3520,-1792),
    (9,1,6,55,28),
    (10,4,8,-784,384),
    (15,1,24,48904948168769,4629030161744),
    (15,4,24,10938430681409,-4979850040384),
    (18,8,3,-56,2),
    (23,4,24,12585501794452895,691036194153072),
    (25,1,4,-49,-24),
    (29,14,24,108086862183170255,-12976932915384888)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_339 : covered 339 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (6,0,2,6,0),
    (7,1,5,127,1),
    (11,2,10,-137947,3192),
    (14,6,10,-494432,8128),
    (17,6,10,405343,52260),
    (19,5,10,2013251,-55360),
    (21,6,10,3754593,-61722),
    (22,2,5,608,84),
    (23,9,10,4802411,-164574)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_341 : covered 341 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (7,2,6,-339,2),
    (11,0,2,11,0),
    (14,2,3,4,2),
    (17,7,6,4789,-42),
    (22,0,2,22,0),
    (23,10,6,9129,308)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_345 : covered 345 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (5,0,2,5,0),
    (6,0,2,6,0),
    (10,0,2,10,0),
    (11,5,4,-109,-2),
    (13,5,4,-61,6),
    (15,0,2,15,0),
    (22,6,4,-436,8),
    (23,0,2,23,0),
    (26,8,4,-244,-24)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_347 : covered 347 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,1,10,-3121,-6),
    (10,4,5,8,12),
    (19,3,10,-1855155,62252),
    (25,9,5,-3121,6)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_349 : covered 349 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,13,229,-47),
    (6,2,26,12201500672,-176340992),
    (7,3,26,54477116957,3032707110),
    (9,2,13,-1489441,21526),
    (13,2,26,195243549526931,-8764123808676),
    (14,4,13,24899712,-498880),
    (17,4,13,7767795,3755462),
    (18,2,26,-15523865859137536,525299006930944),
    (19,9,13,125851859,-6128319),
    (21,4,26,-126707324725953317,3344363891009128),
    (21,10,26,35573578389148757,5689712730241892),
    (26,2,13,-1428388608,25131712)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_353 : covered 353 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,2,24,-234053649,2613848),
    (7,1,8,1695,64),
    (10,2,24,-958683746304,10706321408),
    (11,3,3,25,1),
    (13,3,24,23206349458575,-77734522984),
    (14,6,8,27120,-1024),
    (17,5,12,2160225,-904784),
    (19,4,4,-345,4),
    (22,8,6,-648,-400),
    (25,12,12,-234053649,2613848),
    (26,10,24,95053207382323200,318400606142464)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_355 : covered 355 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,8,-61,2),
    (5,0,2,5,0),
    (6,2,8,-976,-32),
    (7,2,16,3401779,-174666),
    (9,1,4,-61,2),
    (10,0,2,10,0),
    (11,4,16,-190727501,3671886),
    (14,2,16,870855424,-44714496),
    (15,5,8,-38125,-1250),
    (17,2,16,-865448621,-259772898),
    (18,8,4,-244,-8),
    (21,2,16,33256105139,676153330),
    (21,5,16,27262170541,-983914822),
    (22,4,16,48826240256,-940002816),
    (23,7,16,78309235699,-19645446),
    (27,10,8,292739,16646)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_357 : covered 357 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (5,1,6,-113,2),
    (6,0,2,6,0),
    (7,0,2,7,0),
    (10,4,6,-904,-16),
    (11,1,6,-1219,-20),
    (13,1,6,-2155,16),
    (14,0,2,14,0),
    (15,6,6,-3051,54),
    (17,0,2,17,0),
    (21,0,2,21,0),
    (22,10,6,9752,-160),
    (25,6,3,-113,2),
    (26,12,6,-17240,-128)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_359 : covered 359 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (13,6,12,1000587,176222),
    (17,8,6,-1549,174),
    (19,2,4,-357,2),
    (23,8,3,-107,1),
    (26,6,12,64037568,11278208)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_365 : covered 365 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,0,2,5,0),
    (10,0,2,10,0),
    (17,1,6,4767,-44),
    (19,7,3,17,-3),
    (23,11,6,6083,-390),
    (29,13,6,-23221,-276)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_367 : covered 367 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,40,-1002160685,123269158),
    (5,1,40,-4077547319149,-3516857152494),
    (6,2,40,1050841642434560,129257080619008),
    (7,1,5,-101,-3),
    (9,2,20,1002160685,123269158),
    (10,4,40,4275618257723981824,-3687692005533548544),
    (11,5,40,75567772553001344365,-24674504139719993442),
    (14,6,10,115040,-19392),
    (15,1,5,871,1),
    (15,4,20,-95938355069,20987913514),
    (18,2,20,-1026212541440,-126227617792),
    (19,8,8,94355,3318),
    (21,1,40,150306407739632386518779155,8641629668023184457300958),
    (21,8,8,-193805,-598),
    (22,6,40,79238552672535937668874240,25873092852811031843438592),
    (23,5,4,-205,-18),
    (25,4,20,-4077547319149,3516857152494),
    (27,7,40,32525818750282815568021489555,-1003455483860727254868169358),
    (30,14,10,24253024,-55744)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_371 : covered 371 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (7,0,2,7,0),
    (13,5,4,-43,-6),
    (14,0,2,14,0),
    (26,8,4,172,-24)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_373 : covered 373 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,13,757,37),
    (5,2,26,-1220567701,665712),
    (6,2,26,-3671859200,-458899456),
    (9,1,13,-448225,56018),
    (10,2,13,23552,115776),
    (15,2,26,574908681473461,68075372713418),
    (15,7,26,-519269234087989,68672150235818),
    (17,6,13,-94102791,1185956),
    (18,8,26,17531326685831168,-411380417331200),
    (23,6,26,123157586111254483,17894719784414970),
    (25,2,13,-1220567701,665712),
    (27,8,13,1885515161,25821301)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_377 : covered 377 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,1,10,1269,104),
    (7,3,10,-9293,-510),
    (10,4,10,40608,-3328),
    (11,4,10,124105,3738),
    (13,0,2,13,0),
    (14,4,10,-297376,16320),
    (19,5,10,1841985,-60262),
    (22,4,5,-2136,-28),
    (25,11,5,1269,104),
    (26,0,2,26,0)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_379 : covered 379 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,22,-96491,-5396),
    (6,2,11,9088,608),
    (9,4,11,-96491,-5396),
    (11,1,22,206773743533,-7140446352),
    (13,3,22,-1792137526513,328834230),
    (18,4,22,26132548499456,-2132645625856),
    (22,10,11,-22447616,-325728),
    (23,1,11,-26838423,553841),
    (26,10,11,153024,-2200480),
    (27,5,22,-5490446597400973,-31625916690140)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_381 : covered 381 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (6,0,2,6,0),
    (7,1,6,89,12),
    (14,6,6,-712,96),
    (19,6,3,-1,3),
    (21,6,6,-2403,324)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_383 : covered 383 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,2,8,-141,22),
    (7,2,12,-103725,2006),
    (10,2,8,-2256,352),
    (11,2,24,-3107842179795,-15792786026),
    (13,1,24,-20570546993805,-395228338586),
    (14,2,12,6638400,-128384),
    (17,4,3,-43,2),
    (22,2,24,12729721568440320,64687251562496),
    (23,4,6,-6983,-360),
    (25,3,4,-141,-22),
    (26,12,24,84256960486625280,-1618855274848256)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_385 : covered 385 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,8,-59,-2),
    (5,0,2,5,0),
    (6,2,8,-944,32),
    (7,0,2,7,0),
    (9,2,4,-59,2),
    (10,0,2,10,0),
    (11,0,2,11,0),
    (13,6,4,29,-6),
    (14,0,2,14,0),
    (15,5,8,-36875,1250),
    (18,2,4,236,-8),
    (19,3,8,-128539,-774),
    (21,7,8,-141659,-4802),
    (22,0,2,22,0),
    (23,9,8,276341,-1590),
    (26,6,4,116,-24),
    (27,11,8,339781,14726),
    (29,10,8,656741,-9462)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_389 : covered 389 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (11,5,7,-557,157),
    (17,2,7,11575,-596),
    (19,1,7,3383,1065),
    (22,6,14,2414934144,-22386944),
    (23,2,14,-2054556931,-97340154),
    (29,11,14,-6654056213,570574248)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_391 : covered 391 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,12,-53,-26),
    (6,2,12,-3392,1664),
    (7,3,6,71,12),
    (9,1,6,-53,-26),
    (14,4,6,-568,96),
    (17,0,2,17,0),
    (18,8,3,52,2),
    (19,4,12,-41765077,774426),
    (21,4,12,-28944677,2887054),
    (21,10,4,-341,10),
    (23,0,2,23,0),
    (27,1,4,-53,-26)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_393 : covered 393 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (5,2,8,101,-22),
    (6,0,2,6,0),
    (10,2,8,1616,-352),
    (15,3,8,8181,1782),
    (17,8,4,-235,-6),
    (25,8,4,101,22),
    (30,12,8,130896,-28512)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_395 : covered 395 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,0,2,5,0),
    (7,1,8,979,-78),
    (10,0,2,10,0),
    (13,4,4,11,6),
    (14,6,8,15664,1248),
    (17,3,8,82099,546),
    (26,4,4,44,24),
    (29,14,8,659261,-9114)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_397 : covered 397 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,21,80893,2221),
    (5,1,42,-92259800108389,16602547706196),
    (6,2,42,-5509221858672640,753562720141312),
    (7,2,14,689357,15990),
    (9,4,21,2627001695,359326706),
    (10,4,21,20081299456,-866927616),
    (11,3,7,-2661,125),
    (13,5,6,1403,-60),
    (14,2,7,9840,104),
    (15,1,42,4979163241374459076197899,-10463510896329391665586),
    (15,4,14,168952981,-903266),
    (18,4,42,200522781573401255679623168,-3959221086200074527047680),
    (19,2,21,26509062453875,-120238551249),
    (21,2,42,5335340674638976041862900555,84504504470249213671495892),
    (21,5,42,-5820010055320406221040513285,-18210427694132652523680808),
    (22,8,14,681642112,-85152000),
    (25,9,21,-92259800108389,-16602547706196),
    (26,8,3,120,2),
    (27,4,7,-80893,-2221),
    (30,14,21,-95632246196224,114728941732864)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_399 : covered 399 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (6,0,2,6,0),
    (7,0,2,7,0),
    (11,4,4,-107,-2),
    (14,0,2,14,0),
    (17,1,4,61,10),
    (19,0,2,19,0),
    (21,0,2,21,0),
    (22,4,4,-428,-8),
    (31,15,4,733,22)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_401 : covered 401 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (11,1,3,23,1),
    (13,2,12,-178473,-170324),
    (22,10,6,-2184,-368),
    (23,7,4,-273,-16),
    (26,2,12,11422272,10900736)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_403 : covered 403 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,14,-913,-70),
    (5,2,14,70871,1158),
    (6,2,14,-116864,8960),
    (9,2,7,-913,70),
    (10,2,7,3088,24),
    (13,0,2,13,0),
    (15,2,14,-130039583,3903716),
    (15,7,14,629137,-6018224),
    (18,2,14,-398826368,-16360960),
    (19,7,14,-878755195,-5765904),
    (25,12,7,70871,1158),
    (26,0,2,26,0),
    (27,2,14,-10056358103,101408510),
    (29,8,14,11113310315,464700024)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_407 : covered 407 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,1,6,51,-4),
    (10,4,6,408,32),
    (11,0,2,11,0),
    (17,6,6,-2413,-150),
    (22,0,2,22,0),
    (25,6,3,51,-4)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_409 : covered 409 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,7,37,1),
    (6,2,14,70528,-9472),
    (7,1,28,-254468943553,21981101388),
    (9,1,7,551,74),
    (13,1,28,-1329603262049689,-129580326770040),
    (14,6,28,-4169219171172352,-360138365140992),
    (17,7,14,295307423,-9961500),
    (18,8,14,-534498176,-10438144),
    (21,1,28,-403674135185214281,-112539391208524640),
    (21,8,4,-377,8),
    (26,12,28,21784219845422104576,-2123044073800335360),
    (27,10,7,-40145,3289),
    (29,9,28,-296887901037457818119,697950239150261880)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_411 : covered 411 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (6,0,2,6,0),
    (7,2,5,-97,-3),
    (11,5,10,22133,5564),
    (13,6,10,-300007,7630),
    (14,2,10,64352,18624),
    (21,9,10,-488673,-141426),
    (22,6,5,1712,-52),
    (23,11,10,-5206357,131990),
    (26,6,10,-9600224,244160)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_413 : covered 413 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,2,6,-111,2),
    (7,0,2,7,0),
    (10,2,6,888,-16),
    (14,0,2,14,0),
    (23,5,6,-4733,-390),
    (25,7,3,-111,2)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_415 : covered 415 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,10,77,8),
    (5,0,2,5,0),
    (6,2,10,-2464,256),
    (9,4,5,77,8),
    (10,0,2,10,0),
    (15,5,10,240625,-25000),
    (18,4,10,-1510112,39424),
    (19,5,10,-1763209,-60342),
    (27,13,10,-11814187,-282664),
    (30,10,5,4000,100)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_417 : covered 417 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (5,1,8,347,-18),
    (6,0,2,6,0),
    (10,4,8,5552,288),
    (15,6,8,28107,-1458),
    (17,4,4,11,-10),
    (25,4,4,347,18),
    (29,6,8,560219,-14950)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_419 : covered 419 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (7,3,7,135,31),
    (11,3,14,16368973,-365268),
    (14,4,14,100747904,1071360),
    (19,6,14,-860740203,8328932),
    (22,8,7,-47904,-488),
    (23,6,7,-15943,1939)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_421 : covered 421 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,13,-1205,13),
    (6,2,26,-10729283584,-256655360),
    (9,2,13,1309727,31330),
    (11,4,13,-5625303,-58471),
    (13,4,26,279067759681811,-4056389303292),
    (17,5,13,88484535,-1569856),
    (18,2,26,-7281899935571968,-672296909373440),
    (22,4,26,235645792581115904,5388977630625792),
    (23,3,26,-115798770426042067,16905609791579190),
    (26,4,13,-1543903488,10761664),
    (27,7,13,-1235282855,54779101),
    (29,12,26,-1540086162513063613,-349598745556342116)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_427 : covered 427 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,22,-27935,5986),
    (5,1,22,38497043,-1027812),
    (6,2,22,57210880,12259328),
    (7,0,2,7,0),
    (9,1,11,-27935,5986),
    (10,4,22,-78841944064,-2104958976),
    (11,2,22,20617884355,-9737638668),
    (13,2,22,-274051043125,60605211744),
    (14,0,2,14,0),
    (15,1,11,2532643,51163),
    (15,4,11,1077061,93649),
    (17,8,22,26407665623267,-747515849190),
    (18,8,22,-61072038213632,684928655360),
    (19,1,22,106989231442769,-1576794830070),
    (21,7,22,-55236622565705,11836277883598),
    (22,2,11,16463488,605664),
    (25,11,11,38497043,-1027812),
    (26,2,22,-561256536320000,124119473651712),
    (27,8,22,2542691802030745,169161981816074),
    (29,4,22,-7595685156641665,-326714547045102),
    (30,14,22,8558193196079104,-530749906161664),
    (31,13,22,-25405877412869105,12436775817972)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_429 : covered 429 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (6,0,2,6,0),
    (11,0,2,11,0),
    (13,0,2,13,0),
    (17,3,4,-283,2),
    (19,4,4,-211,-10),
    (22,0,2,22,0),
    (23,4,4,-43,18),
    (26,0,2,26,0),
    (31,14,4,389,30)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_431 : covered 431 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (13,3,8,-13677,-854),
    (23,9,4,-333,-14),
    (26,10,8,218832,-13664)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_433 : covered 433 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,11,-269,-11),
    (5,2,44,-2047231453923769,41523877492548),
    (6,2,22,66406400,12120064),
    (7,3,44,-3832883807355588625,-26227428462535056),
    (9,4,11,32425,-5918),
    (10,2,44,8586711076118280011776,-174163765462504046592),
    (11,5,11,532095,1589),
    (14,4,44,16076279884726774792192000,-110005808110124635521024),
    (15,2,44,46138765422908278499648671,-2001439670268593234617432),
    (15,7,44,-73740141212910661547941471,430057278230177051640032),
    (17,1,22,-32535246755233,-366023187180),
    (18,4,22,-59961955039232,-785986150400),
    (21,4,4,-425,4),
    (21,10,44,103503486326370215407897145575,2238887438935114743421110604),
    (22,6,22,575362063235072,-3463163719680),
    (23,10,44,-677745888275925866776754961265,-20525589843098710905021129576),
    (25,3,22,-2047231453923769,-41523877492548),
    (27,5,11,65097193,1235267),
    (29,2,44,72496534408688458530353636754505,4417749858175955419842066544404),
    (30,8,44,309288569249876039373177103581184,1803790962309944528401992777728),
    (33,16,11,-127996741,-6280486)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_435 : covered 435 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (5,0,2,5,0),
    (6,0,2,6,0),
    (10,0,2,10,0),
    (13,1,4,-121,-4),
    (15,0,2,15,0),
    (19,2,4,71,-12),
    (23,2,4,239,16),
    (26,12,4,-484,16),
    (29,0,2,29,0)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_437 : covered 437 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,1,10,2441,66),
    (7,1,10,11943,400),
    (10,4,10,78112,-2112),
    (13,6,10,118707,11900),
    (14,6,10,-382176,12800),
    (19,0,2,19,0),
    (23,0,2,23,0),
    (25,1,5,2441,66),
    (26,6,5,-2800,-68),
    (29,5,10,-14100125,503868)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_439 : covered 439 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,20,16027,1918),
    (6,2,20,16411648,-1964032),
    (7,2,10,-5143,540),
    (9,2,10,16027,-1918),
    (14,2,5,-432,-20),
    (18,2,5,1096,-28),
    (21,2,4,-437,2),
    (21,5,20,-5674311054283,-529344615098),
    (27,11,20,-151180996737749,4716986280230)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_443 : covered 443 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,2,18,314911,64758),
    (10,2,9,24096,688),
    (11,4,18,2044091035,-39488964),
    (17,7,3,-37,2),
    (19,8,18,106877191965,10229015084),
    (22,4,9,-283456,-35664),
    (25,8,9,314911,-64758),
    (29,10,6,16415,-606)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_445 : covered 445 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,12,551,-16),
    (5,0,2,5,0),
    (6,2,12,35264,1024),
    (9,1,6,551,-16),
    (10,0,2,10,0),
    (11,1,3,-21,1),
    (15,5,12,8609375,250000),
    (18,8,6,4408,128),
    (22,10,6,3592,-336),
    (27,1,4,551,-16),
    (29,3,4,761,12),
    (30,10,12,551000000,-16000000)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_447 : covered 447 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (5,1,14,77827,-228),
    (6,0,2,6,0),
    (7,3,7,-907,1),
    (10,4,14,-9961856,-29184),
    (13,4,14,26973617,1894830),
    (14,4,14,105184640,232192),
    (15,6,14,-170207649,498636),
    (21,3,14,1797178185,-3967218),
    (23,7,14,-3107607847,-46530760),
    (25,9,7,77827,228),
    (26,4,14,3452622976,242538240),
    (29,11,14,-3452846741,-565246360),
    (30,6,7,-147744,216)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_449 : covered 449 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (11,2,6,433,-42),
    (13,5,12,-4700073,-36668),
    (22,2,3,-84,2),
    (26,8,12,-300804672,2346752),
    (29,1,4,-57,-28)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_451 : covered 451 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,14,1531,52),
    (6,2,14,-195968,6656),
    (7,1,14,433141,-23322),
    (9,4,7,1531,52),
    (11,0,2,11,0),
    (14,6,14,55442048,2985216),
    (17,4,14,186822991,-12164568),
    (18,4,14,12166016,-20380672),
    (21,1,14,-1757033959,13182650),
    (21,8,14,-430756217,-58229314),
    (22,0,2,22,0),
    (23,8,7,46287,1183),
    (27,4,14,7613759453,-238829500),
    (31,11,7,146419,-2595)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_453 : covered 453 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (5,2,14,-74989,728),
    (6,0,2,6,0),
    (7,2,14,-24775,27348),
    (10,2,7,448,104),
    (13,2,14,-39194905,-1627962),
    (14,2,14,3171200,-3500544),
    (15,3,14,-164000943,-1592136),
    (19,5,7,-12967,895),
    (21,9,14,54182925,-59810076),
    (25,12,7,-74989,728),
    (26,2,14,5016947840,208379136),
    (29,14,14,-8047662395,-506898724),
    (30,12,14,-20992120704,203793408)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_455 : covered 455 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,0,2,5,0),
    (7,0,2,7,0),
    (10,0,2,10,0),
    (11,5,4,-9,-4),
    (13,0,2,13,0),
    (14,0,2,14,0),
    (17,5,4,159,8),
    (22,6,4,-36,16),
    (26,0,2,26,0),
    (31,12,4,831,-16)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_457 : covered 457 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,9,-137,1),
    (5,1,36,2401668108071,98032647216),
    (6,2,18,9141760,140288),
    (9,2,9,17855,274),
    (10,4,36,629582884522164224,-25698670271791104),
    (13,3,36,-63792419346292026025,3063290408281161912),
    (15,1,12,5764241,-324964),
    (15,4,36,-275859706922508866129,-48025178379606206516),
    (17,2,6,-3313,120),
    (18,2,18,128092959232,5009684480),
    (19,6,9,-456535,11181),
    (23,11,4,-385,-12),
    (25,6,18,2401668108071,98032647216),
    (26,10,36,-16722799977114376870297600,-803023200788456908259328),
    (27,2,3,137,1),
    (30,4,36,-72314967011494164202520576,-12589512361143489400930304),
    (30,14,12,-368911424,-20797696)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_461 : covered 461 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (7,3,18,-10563843,1282630),
    (13,1,18,4491063123,316374800),
    (14,4,9,87328,-3760),
    (17,8,3,-35,2),
    (19,3,9,-231427,17085),
    (26,12,9,-1965824,41200),
    (29,8,6,-20789,-420),
    (31,15,18,953986371771,-870175593770)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_463 : covered 463 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,40,-1458723245,104073574),
    (5,2,8,-301,-18),
    (6,2,40,1529582185349120,109129051930624),
    (9,1,20,1458723245,-104073574),
    (10,2,8,-4816,-288),
    (11,3,40,398563825557037843885,17810480347071244626),
    (13,6,40,-18358809836509359828205,161468522203057004826),
    (15,2,10,-758449,-1232),
    (15,7,20,-291722896829,16346128678),
    (17,3,5,-891,26),
    (18,8,20,-1493732602880,-106571339776),
    (19,9,40,-37210879843381635277546835,174993137231754393085974),
    (22,8,40,-417924461947296514189557760,18675642240410577404952576),
    (25,7,4,-301,-18),
    (26,6,40,19250607383127638491219886080,-169312017137592701892427776),
    (27,10,40,-40788093450590441731490313235,379470092869844351370567374),
    (30,2,5,4928,4),
    (30,8,20,-298724246352896,-16738435766272),
    (33,14,10,-33982493,-637870)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_465 : covered 465 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (5,0,2,5,0),
    (6,0,2,6,0),
    (7,1,6,157,10),
    (10,0,2,10,0),
    (11,4,6,1021,-28),
    (14,6,6,1256,-80),
    (15,0,2,15,0),
    (19,1,3,77,1),
    (21,6,6,4239,-270),
    (22,4,6,-8168,224),
    (23,6,6,12137,-28),
    (30,0,2,30,0),
    (33,15,6,27567,-756)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_467 : covered 467 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,1,26,1209195311,-5471634),
    (7,2,13,-311009,417),
    (10,4,13,3154816,7104),
    (11,1,26,-30824722274245,508655437248),
    (14,2,26,791053809704960,-2124853297152),
    (17,1,13,12207029,3231862),
    (19,4,26,36556995666825885,-680124284753528),
    (22,10,13,517361664,4027072),
    (23,3,13,-201981047,22270481),
    (25,4,13,1209195311,5471634),
    (29,9,26,-3539993571692238665,315123691933743738),
    (34,16,26,78696897895565352960,646372280860639232)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_469 : covered 469 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,8,-53,-2),
    (6,2,8,-848,32),
    (7,0,2,7,0),
    (9,4,4,-53,-2),
    (14,0,2,14,0),
    (18,4,4,-212,-8),
    (21,7,8,-127253,-4802),
    (27,13,8,447691,-9350)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_471 : covered 471 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (6,0,2,6,0),
    (11,2,6,-1181,20),
    (22,2,6,-9448,160),
    (23,1,6,11383,-140),
    (31,9,3,79,-5)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_473 : covered 473 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,2,8,453,14),
    (10,2,8,7248,224),
    (11,0,2,11,0),
    (13,4,8,24261,-490),
    (19,2,4,189,-10),
    (22,0,2,22,0),
    (25,2,4,453,14),
    (26,4,8,388176,-7840)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_479 : covered 479 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (7,1,8,1443,-62),
    (13,2,16,-731861757,-11639818),
    (14,6,8,-23088,-992),
    (19,7,16,-3085510941,-539582530),
    (23,10,4,-429,10),
    (26,2,16,187356609792,2979793408),
    (29,12,16,-90902362083,15893146402)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_481 : covered 481 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,7,-35,1),
    (6,2,14,33664,8960),
    (7,2,14,-819331,-2682),
    (9,1,7,263,-70),
    (13,0,2,13,0),
    (14,2,14,-104874368,-343296),
    (18,8,14,594512768,-4712960),
    (19,8,14,27493577,28805946),
    (21,2,14,-34878173,-58058536),
    (21,5,14,-396089933,-56647804),
    (23,2,14,-2628871853,-69762510),
    (26,0,2,26,0),
    (27,8,7,-58135,2713),
    (29,13,14,9826977157,-457086444)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_483 : covered 483 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (5,2,6,-13,-4),
    (6,0,2,6,0),
    (7,0,2,7,0),
    (10,2,6,-104,-32),
    (13,3,6,1553,-50),
    (14,0,2,14,0),
    (15,3,6,351,-108),
    (21,0,2,21,0),
    (23,0,2,23,0),
    (25,3,3,-13,4),
    (26,10,6,-12424,-400),
    (29,7,6,-22945,-266),
    (30,12,6,-2808,-864)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_485 : covered 485 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,0,2,5,0),
    (10,0,2,10,0),
    (11,3,3,-19,1),
    (17,4,6,-4593,-56),
    (22,8,6,4872,-304),
    (29,4,6,10421,-708)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_487 : covered 487 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,12,-245,22),
    (5,1,12,14651,-174),
    (6,2,12,-15680,-1408),
    (9,4,6,-245,22),
    (10,4,12,937664,11136),
    (11,4,12,-1490075,-30702),
    (13,1,12,-83125,-154638),
    (15,1,6,2401,76),
    (15,4,3,49,1),
    (18,4,3,44,2),
    (22,4,12,-95364800,-1964928),
    (25,1,6,14651,-174),
    (26,12,12,-5320000,9896832),
    (27,5,4,-245,-22),
    (30,4,6,-11416,-784),
    (30,14,3,-152,2),
    (31,7,3,-145,-3)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_489 : covered 489 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (6,0,2,6,0),
    (7,3,12,-37,-3762),
    (11,1,6,-1277,-12),
    (13,6,4,-157,2),
    (14,4,12,2368,-240768),
    (17,5,6,-3889,96),
    (21,3,12,26973,2742498),
    (22,10,6,10216,-96),
    (26,6,4,-628,8),
    (31,13,12,13898987,28375758),
    (33,12,3,-27,6)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_491 : covered 491 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (17,2,5,-43,38),
    (19,5,10,2474163,3124),
    (29,2,10,15560887,-426426),
    (31,14,5,-2613,-149)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_493 : covered 493 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,22,35047,5530),
    (5,2,22,48739997,-93384),
    (6,2,22,-71776256,11325440),
    (7,1,22,-905405485,55981578),
    (9,2,11,35047,-5530),
    (10,2,22,99819513856,-191250432),
    (11,2,22,-47363807615,-8960099694),
    (14,6,22,1854270433280,114650271744),
    (15,2,22,1199006944139,-272805012458),
    (15,7,22,-2217374405579,-266259354362),
    (17,0,2,17,0),
    (18,2,22,-59237325191168,-793845391360),
    (21,1,22,-336975778604035,-3044905967884),
    (21,8,22,273512286538445,6968878696216),
    (22,2,22,-97001077995520,-18350284173312),
    (23,7,22,-322535348095165,28552243564758),
    (25,8,11,48739997,93384),
    (27,11,22,-3127244160154577,146367435974690),
    (29,0,2,29,0),
    (30,2,11,87347392,3198176),
    (30,8,11,81158848,3359456),
    (33,13,11,-40904801,-7040084)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_497 : covered 497 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,1,8,-369,16),
    (7,0,2,7,0),
    (10,4,8,-5904,-256),
    (14,0,2,14,0),
    (17,3,8,34815,2408),
    (23,8,4,-465,8),
    (25,9,4,-369,-16),
    (34,14,8,557040,-38528)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_499 : covered 499 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,26,-610259,46624),
    (6,2,13,-63488,3008),
    (9,1,13,610259,-46624),
    (11,5,26,214967857493,-1092776172012),
    (13,4,26,151143910237031,-8308243039074),
    (18,8,26,14721300350296064,-466169292652544),
    (19,3,26,42043047879147283,28934711743548),
    (22,6,13,377207552,11866176),
    (26,4,13,-1363694208,24954688),
    (27,1,26,3744508517688265717,-49057849263593120),
    (31,5,13,-1349113867,-150474993),
    (33,16,13,7271755805,46543034)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_501 : covered 501 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (6,0,2,6,0),
    (13,5,8,27893,194),
    (17,1,8,-29371,2470),
    (19,9,4,-307,6),
    (26,8,8,-446288,3104),
    (29,10,4,173,26),
    (34,16,8,469936,39520)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_503 : covered 503 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,2,20,-9115989,-110422),
    (7,3,10,-8343,460),
    (10,2,20,-9334772736,-113072128),
    (14,4,5,-368,20),
    (19,1,20,-5360593107045,93814752314),
    (23,11,5,1037,-73),
    (25,12,10,-9115989,-110422),
    (29,3,4,-165,-26),
    (35,17,20,-453356610974619,-85789812526162)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_505 : covered 505 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,14,1177,58),
    (5,0,2,5,0),
    (6,2,7,464,-8),
    (9,4,7,1177,58),
    (10,0,2,10,0),
    (13,2,14,-3845227,1970724),
    (15,5,14,91953125,-4531250),
    (18,4,14,-257575808,17476096),
    (19,4,7,-20627,681),
    (23,5,14,3350022637,-19144698),
    (26,2,14,492189056,-252252672),
    (27,4,14,-10366534607,43984126),
    (29,11,14,-7652159611,-486452796),
    (30,10,14,11770000000,580000000)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_509 : covered 509 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (7,2,18,-33309891,-713926),
    (11,4,9,-10343,1487),
    (13,3,18,10498292451,-46921564),
    (14,2,9,-42464,4304),
    (17,6,3,-29,-2),
    (22,4,18,-1097724105216,-15749161984),
    (26,10,9,2324288,5168),
    (31,6,6,-28773,242)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_511 : covered 511 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,16,5539,-110),
    (6,2,16,1417984,28160),
    (7,0,2,7,0),
    (9,2,8,5539,110),
    (11,1,16,203516483,2105526),
    (14,0,2,14,0),
    (17,7,8,33443,-2394),
    (18,2,8,-88624,-1760),
    (19,2,16,-15330164797,-228642426),
    (21,7,16,31931232739,-634128110),
    (22,10,16,-52100219648,539014656),
    (23,6,4,-493,6),
    (27,2,16,-35549739581,8764289930),
    (29,14,16,316105591523,-12127975806),
    (31,1,4,-61,-30),
    (33,10,8,-1071677,15886)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_515 : covered 515 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,0,2,5,0),
    (10,0,2,10,0),
    (11,2,6,919,-30),
    (13,6,6,1167,58),
    (22,2,6,7352,-240),
    (26,6,3,116,2)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_517 : covered 517 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,11,49,13),
    (5,1,22,-39798929,879726),
    (6,2,22,-352962560,-2609152),
    (7,3,22,-1650078643,-33882570),
    (9,1,11,-172345,1274),
    (10,4,22,81508206592,1801678848),
    (11,0,2,11,0),
    (14,4,11,578880,59936),
    (15,1,22,5700269283089,-202320213016),
    (15,4,22,-8018023553921,-100912541924),
    (18,8,22,-57394254727168,-899348602880),
    (19,7,22,-72367998400981,-2838811767120),
    (21,4,22,239748752145715,-7941691717832),
    (21,10,22,-329016855309955,-3737291335468),
    (22,0,2,22,0),
    (23,1,22,877329050505577,11558453407740),
    (25,4,11,-39798929,-879726),
    (27,10,11,-25570013,-2178059),
    (30,4,22,16420912238430208,206668885860352),
    (30,14,22,-11674151491766272,-414351796256768),
    (31,12,22,19849086398011345,-493286130297348),
    (33,11,22,49172039871452795,363487068358414)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_519 : covered 519 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (6,0,2,6,0),
    (17,4,6,-4429,-66),
    (19,8,6,-4213,-168),
    (29,8,6,17477,528),
    (31,4,3,143,-3)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_521 : covered 521 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (7,1,12,116607,484),
    (11,5,3,-17,1),
    (14,6,12,-7462848,30976),
    (22,6,6,6024,-272),
    (23,4,4,-513,4)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_523 : covered 523 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,42,-3820710947,-301083380),
    (5,2,42,-476348006235889,-667643610582),
    (6,2,21,-83439616,-3783680),
    (7,2,7,247,-27),
    (9,4,21,-3820710947,-301083380),
    (10,2,21,-716179456,977513472),
    (14,2,14,89795200,1707264),
    (15,2,21,1873250688803,-37600305011),
    (15,7,7,-8723,301),
    (17,5,3,-27,-2),
    (18,4,42,-168240506156794166569336832,4824928368672682478141440),
    (21,2,42,-5242894743512156121555262015,-79721538408985928689772486),
    (21,5,42,5597340371905366790960714465,51790169272923451939249486),
    (23,9,7,37161,-1391),
    (25,2,21,-476348006235889,-667643610582),
    (27,13,14,3820710947,301083380),
    (30,2,42,4257745345880735782349031079936,-295424951891247308438065119232),
    (30,8,14,2390773376,-672159488),
    (31,15,21,4549818768849341,10916665212735),
    (34,12,6,27640,864)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_527 : covered 527 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,1,8,-429,-14),
    (10,4,8,-6864,224),
    (13,5,8,-23085,518),
    (17,0,2,17,0),
    (23,2,4,-525,2),
    (25,11,4,-429,-14),
    (26,8,8,369360,8288),
    (31,0,2,31,0)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_533 : covered 533 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,2,10,2059,72),
    (10,2,5,288,4),
    (11,1,10,131449,-2850),
    (13,0,2,13,0),
    (19,6,10,2424849,-15350),
    (22,10,10,4206368,91200),
    (25,3,5,2059,-72),
    (26,0,2,26,0),
    (29,6,10,877725,627644),
    (31,9,10,-6294075,-855406)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_535 : covered 535 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,18,9197,-532),
    (5,0,2,5,0),
    (6,2,18,4708864,272384),
    (7,1,18,29001977,857784),
    (9,1,9,9197,-532),
    (10,0,2,10,0),
    (13,3,18,10599875047,9572934),
    (14,6,9,133248,-1648),
    (15,5,18,17962890625,1039062500),
    (17,1,6,4717,42),
    (18,8,18,-111744445952,5010231296),
    (21,1,18,755016146629,-7540012316),
    (21,8,6,7549,164),
    (26,10,18,-5427136024064,4901342208),
    (27,8,6,9197,532),
    (30,10,9,3800000,-70000),
    (34,16,3,28,6),
    (35,15,18,56644486328125,1675359375000)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_537 : covered 537 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (5,1,16,11861,-11914),
    (6,0,2,6,0),
    (7,2,16,5678165,-30382),
    (10,4,16,-3036416,-3049984),
    (11,2,8,13925,-138),
    (14,2,16,1453610240,-7777792),
    (15,6,16,77820021,-78167754),
    (19,3,4,-355,2),
    (21,9,16,37254440565,-199336302),
    (22,2,8,-222800,2208),
    (25,1,8,11861,-11914),
    (29,12,16,440549797685,7231368498),
    (30,6,16,-19921925376,20010945024),
    (33,9,8,1127925,11178),
    (35,16,4,509,34)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_541 : covered 541 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,11,-215,-11),
    (6,2,22,-173459456,-9687040),
    (9,4,11,-84697,4730),
    (13,6,22,1339975012619,36179694312),
    (18,4,22,-34885418989568,-1640926453760),
    (19,1,11,10738151,33057),
    (26,6,11,56633088,654176),
    (27,5,11,-74506315,-85283),
    (29,7,22,-11553306803751973,-119199193486296),
    (37,18,22,32191507650176963,-5319582191325360)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_543 : covered 543 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (5,2,14,77401,-322),
    (6,0,2,6,0),
    (10,2,14,9907328,-41216),
    (11,5,14,-19481405,14384),
    (15,3,7,13041,27),
    (17,6,14,-339610573,-6988710),
    (19,4,14,-882181711,-4372410),
    (22,6,14,2493619840,1841152),
    (23,8,14,3043264553,-46333100),
    (25,8,7,77401,322),
    (29,4,14,-4802701055,-502747786),
    (30,12,14,-21667326336,90139392),
    (33,6,7,-2511,6264)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_545 : covered 545 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,0,2,5,0),
    (7,3,6,-93,-10),
    (10,0,2,10,0),
    (14,4,6,-744,80),
    (17,7,6,4897,-12),
    (34,10,3,-8,6)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_547 : covered 547 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,26,-1478723,-18020),
    (5,1,26,1207223951,-5469414),
    (6,2,13,-21760,-3392),
    (9,2,13,-1478723,18020),
    (10,4,13,3153536,7104),
    (15,1,13,5158579,-1324631),
    (15,4,13,11594581,-1286891),
    (18,2,26,-15002645242912768,436577705328640),
    (25,9,13,1207223951,5469414),
    (27,11,26,-1657484874024844667,111807270682857740),
    (30,4,26,-13740658288461848576,-244465040386801664),
    (30,14,26,-15507236403289235456,111955372594774016)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_551 : covered 551 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (7,2,5,-83,-3),
    (11,3,10,153627,1456),
    (13,4,10,-300243,-6580),
    (14,2,10,96928,-15936),
    (19,0,2,19,0),
    (22,8,10,4916064,-46592),
    (23,5,5,-2141,41),
    (26,4,10,-9607776,-210560),
    (29,0,2,29,0),
    (31,13,10,-28155807,156176)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_553 : covered 553 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,24,-531425,124),
    (5,2,8,-481,12),
    (6,2,24,-2176716800,-507904),
    (7,0,2,7,0),
    (9,1,12,-531425,124),
    (10,2,8,-7696,192),
    (11,4,3,15,1),
    (13,5,24,-2211584386465,-697392239484),
    (14,0,2,14,0),
    (15,2,12,5815279,-294508),
    (15,7,6,-1681,-88),
    (17,4,24,504258738665905,8775469044804),
    (18,8,12,-34011200,-7936),
    (21,7,24,7355606050791425,-1716319612924),
    (22,4,6,7048,-240),
    (25,12,4,-481,12),
    (26,8,24,-9058649646960640,2856518612926464),
    (27,1,8,-531425,124),
    (29,5,4,-265,-24),
    (30,2,12,372177856,-18848512),
    (30,8,6,-13448,704),
    (31,14,24,-779303092707776015,3441496407679596),
    (33,4,24,1613573912899863055,-12694585342400396),
    (33,7,8,-673265,29356)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_555 : covered 555 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (5,0,2,5,0),
    (6,0,2,6,0),
    (10,0,2,10,0),
    (11,1,4,-101,-2),
    (15,0,2,15,0),
    (19,7,4,139,-10),
    (22,10,4,-404,8),
    (30,0,2,30,0),
    (33,12,4,909,18)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_557 : covered 557 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,1,22,3821411,1458456),
    (10,4,11,-232192,6432),
    (13,2,22,-306608949813,-52903402960),
    (17,5,11,5045063,88976),
    (19,8,11,9910655,128061),
    (23,6,22,-778345232829923,16465652550690),
    (25,6,11,3821411,1458456),
    (26,2,11,-39002624,1388960),
    (31,8,22,24323248429251195,220107457117418),
    (34,12,22,34065254482544640,-1838651496398848)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_559 : covered 559 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,18,15469,364),
    (6,2,18,7920128,-186368),
    (7,3,18,-3920311,1201164),
    (9,4,9,15469,364),
    (11,2,18,361432063,69686778),
    (13,0,2,13,0),
    (14,4,9,96576,-3184),
    (17,2,3,-21,-2),
    (18,4,18,-46673629696,-5765853184),
    (21,4,6,-1747,272),
    (21,10,18,549459382987,-17153812712),
    (22,2,18,-185053216256,-35679630336),
    (23,3,9,-831459,31507),
    (26,0,2,26,0),
    (27,4,6,15469,364),
    (29,10,18,4124932962697,-415963020858),
    (33,2,6,34819,266),
    (33,13,18,22768181098109,-1209546039814)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_561 : covered 561 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (6,0,2,6,0),
    (11,0,2,11,0),
    (13,3,4,-103,-4),
    (17,0,2,17,0),
    (22,0,2,22,0),
    (26,10,4,-412,16),
    (29,3,4,-247,24),
    (31,5,4,689,20),
    (33,0,2,33,0)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_563 : covered 563 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,2,22,-14418169,-1390242),
    (7,1,11,-43833,-223),
    (10,2,11,187712,-7584),
    (14,6,22,-3820210247680,40037412864),
    (17,8,11,2995783,149888),
    (23,1,11,-19068631,-723371),
    (25,7,11,-14418169,-1390242),
    (29,11,22,-5149812494361055,329610176417346),
    (34,8,22,-33428407790499840,1839234753757184),
    (35,13,22,3708315077189941,2875138144605012)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_565 : covered 565 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,22,166073,-1834),
    (5,0,2,5,0),
    (6,2,22,340117504,3756032),
    (7,2,22,1811568173,23575182),
    (9,2,11,166073,1834),
    (10,0,2,10,0),
    (11,5,11,-533979,397),
    (13,1,22,-1624970997493,-22485160008),
    (14,2,11,-1969728,-12256),
    (15,5,22,8109033203125,89550781250),
    (17,3,22,34232639419313,48784109088),
    (18,2,22,48700258404352,1247551004672),
    (21,2,22,251994882514189,7237617229568),
    (21,5,22,349710239875069,-592785171004),
    (22,6,22,583588811307008,868309659648),
    (26,12,11,-13084416,-1759712),
    (27,2,22,-2686693535587697,-144775787066638),
    (29,1,22,-9057363268295381,243166080339396),
    (30,10,11,131000000,-700000),
    (33,5,22,-48202073713396703,-452196821206216),
    (33,16,22,46444747243818863,-593019858419812),
    (34,14,22,-70108445530753024,99909855412224)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_569 : covered 569 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (17,1,3,-19,-2),
    (23,9,12,121862433,2491492),
    (29,14,12,333719463,-14596088),
    (31,3,4,-177,-28),
    (34,16,6,33528,608)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_571 : covered 571 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,18,-8867,520),
    (6,2,9,1664,-80),
    (9,1,9,-8867,520),
    (18,8,18,-117848632832,4721500160),
    (19,6,18,148704398621,8474456940),
    (23,10,3,-105,1),
    (27,10,6,-8867,520),
    (31,6,9,-4365811,80385)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_573 : covered 573 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (5,2,8,-139,18),
    (6,0,2,6,0),
    (7,3,16,-2982235,145734),
    (10,2,8,2224,-288),
    (11,3,16,-213954725,-388654),
    (14,4,16,-763452160,-37307904),
    (15,3,8,-11259,-1458),
    (21,3,16,19566443835,-956160774),
    (22,8,16,-54772409600,99495424),
    (23,2,4,-235,-14),
    (25,2,4,-139,18),
    (30,12,8,180144,-23328),
    (31,1,16,442278099845,-21542060894),
    (33,3,16,-1403756950725,-2549958894),
    (35,17,16,1885419886661,-36372786582)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_577 : covered 577 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,28,-4357865,-58028),
    (5,1,56,36128128207064719919,267437180682143304),
    (6,2,28,-71399260160,950730752),
    (7,1,56,-225579869362926201549985,11800674728110873794288),
    (9,4,14,-4357865,-58028),
    (10,4,56,-9698070569689880512969048064,71789621547765528866586624),
    (11,1,7,-2505,-107),
    (13,4,8,-27985,-168),
    (14,6,56,60553635096857524407418130268160,3167719501748118425528149475328),
    (15,1,56,-389634159520755929834091154780351,-22311718711779859279450108404016),
    (15,4,56,-701809763147552863951242455018431,-14232343996374779886661511564704),
    (17,6,14,-375102577,4897200),
    (18,4,7,-5216,712),
    (19,9,28,112374368283653495,23286767861465748),
    (21,1,56,10294804625223842480005694262447462545,-64162884347540294397976746674281432),
    (21,8,56,3479954542724084906358864183699407215,292339800805783503243493409346868232),
    (22,10,14,-887951488,-68616960),
    (25,11,28,36128128207064719919,267437180682143304),
    (26,4,8,447760,2688),
    (27,13,28,-31958717040188903705,-3080541545115844292),
    (29,8,56,-4290443221306524170896717590403927557745,-2603337977671950908838952938686390254632),
    (30,4,56,188390623795765348318857730179432013889536,3820465750615726385775611174520591745024),
    (30,14,56,-104591623284130859489718263479030100525056,5989256386540359097295021278681467191296),
    (33,1,4,-65,-32),
    (33,10,28,1733517205044162866815,-15960818524166904248),
    (34,6,7,-47488,-6600),
    (37,17,56,13039834552223473369992593500517553283143505,-2359795436956855088501901828622740596637048)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_579 : covered 579 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (6,0,2,6,0),
    (7,2,6,-43,10),
    (13,5,12,-3288841,-103820),
    (14,2,6,-344,80),
    (17,7,4,-97,8),
    (19,1,12,-43750969,-508280),
    (21,9,6,-1161,270),
    (26,8,12,-210485824,6644480),
    (31,12,3,29,5),
    (34,10,4,-388,-32),
    (38,18,12,2800062016,-32529920)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_581 : covered 581 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (7,0,2,7,0),
    (11,2,3,13,1),
    (14,0,2,14,0),
    (19,4,6,6693,44),
    (22,2,6,7944,-208),
    (31,4,6,-18017,696)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_583 : covered 583 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,18,-18583,-190),
    (5,2,18,1113499,46992),
    (6,2,18,-9514496,97280),
    (9,2,9,-18583,190),
    (10,2,18,570111488,24059904),
    (11,0,2,11,0),
    (13,2,18,-2369758375,302703162),
    (15,2,3,47,1),
    (15,7,9,118663,-4571),
    (18,2,18,-155256467968,3615508480),
    (22,0,2,22,0),
    (25,3,9,1113499,-46992),
    (26,2,18,1213316288000,-154984018944),
    (27,7,6,18583,190),
    (29,9,6,-23311,210),
    (30,2,6,-8344,-752),
    (30,8,18,-5264150649344,555426378752),
    (33,11,18,-43817741941853,448010061290)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_587 : covered 587 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,1,30,2662501591,-887272134),
    (7,3,5,79,3),
    (10,4,15,-23315712,-623488),
    (11,5,30,-4005433435831325,-34605408436032),
    (13,3,10,-362457,-2350),
    (14,4,10,-138400,-15168),
    (17,4,15,-437614597,47697554),
    (19,2,6,5685,-112),
    (22,6,15,-11578646528,48967296),
    (25,1,15,2662501591,-887272134),
    (26,10,5,-376,-100),
    (31,2,3,-21,5),
    (34,4,30,81245306240855932108800,1367942487840898285568),
    (35,11,30,-111424414266308184316741,2702764742452184384484)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_589 : covered 589 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,8,-43,2),
    (6,2,8,-688,-32),
    (9,1,4,-43,2),
    (18,8,4,-172,-8),
    (19,0,2,19,0),
    (23,8,8,-42683,-8058),
    (27,8,8,528341,-1670),
    (31,0,2,31,0)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_591 : covered 591 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (6,0,2,6,0),
    (7,1,5,125,-1),
    (13,1,10,-45559,10718),
    (14,6,10,462176,8000),
    (17,5,10,132659,-41118),
    (21,6,10,3509649,60750),
    (26,12,10,-1457888,-342976),
    (29,6,10,-13116163,-458676),
    (34,12,5,4984,132)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_593 : covered 593 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (5,2,8,-561,-8),
    (7,2,24,6123272415,-360446096),
    (10,2,8,-8976,-128),
    (13,6,24,-12523042531185,-570475213976),
    (14,2,24,-25080923811840,1476387209216),
    (17,2,3,-13,2),
    (19,7,12,-40055145,-716524),
    (25,8,4,-561,8),
    (26,6,24,-51294382207733760,-2336666476445696),
    (34,2,6,-36600,-416),
    (35,12,12,1739209719,-17285668)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_595 : covered 595 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,1,10,-233,-2),
    (5,0,2,5,0),
    (6,2,10,-7456,64),
    (7,0,2,7,0),
    (9,4,5,-233,-2),
    (10,0,2,10,0),
    (11,3,10,159521,-642),
    (14,0,2,14,0),
    (15,5,5,125,25),
    (17,0,2,17,0),
    (18,4,10,1584928,29824),
    (19,8,10,1311229,60888),
    (21,7,10,3916031,33614),
    (22,8,10,5104672,20544),
    (23,11,10,1375783,182268),
    (27,5,10,-9322097,316214),
    (29,12,10,8392019,542544),
    (30,10,10,-23300000,-200000),
    (31,9,10,27684529,211428),
    (33,8,10,38696353,-169456),
    (33,14,10,35640433,-468628),
    (34,0,2,34,0)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_597 : covered 597 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (3,0,2,3,0),
    (5,1,14,-18589,2196),
    (6,0,2,6,0),
    (10,4,7,-1952,72),
    (11,4,14,1922045,-561208),
    (15,6,14,-40654143,4802652),
    (17,8,14,409720427,-651630),
    (22,4,14,246021760,-71834624),
    (23,5,14,1140017347,-92848090),
    (25,9,7,-18589,-2196),
    (29,13,14,-16632624875,-132347768),
    (30,6,14,-5203730304,614739456),
    (33,15,7,138591,4428),
    (34,8,14,52444214656,-83408640)],?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma table_599 : covered 599 := by
  refine ⟨[
    (1,0,1,1,0),
    (2,0,2,2,0),
    (11,1,12,-1770363,-1882),
    (17,3,3,-11,2),
    (22,10,12,-113303232,120448),
    (29,7,4,-357,-22),
    (34,14,6,37368,-352)],?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma small_indices : ∀ n : Fin 601, 300 < n.val → n.val % 2 = 1 →
    ¬9 ∣ n.val → ¬25 ∣ n.val → ¬49 ∣ n.val → ¬121 ∣ n.val →
    ¬169 ∣ n.val → ¬289 ∣ n.val → ¬361 ∣ n.val → ¬529 ∣ n.val → n.val ∈ [301,303,305,307,309,311,313,317,319,321,323,327,329,331,335,337,339,341,345,347,349,353,355,357,359,365,367,371,373,377,379,381,383,385,389,391,393,395,397,399,401,403,407,409,411,413,415,417,419,421,427,429,431,433,435,437,439,443,445,447,449,451,453,455,457,461,463,465,467,469,471,473,479,481,483,485,487,489,491,493,497,499,501,503,505,509,511,515,517,519,521,523,527,533,535,537,541,543,545,547,551,553,555,557,559,561,563,565,569,571,573,577,579,581,583,587,589,591,593,595,597,599] := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma all_small {d : ℕ} (hd : 300 < d) (hu : d ≤ 600) (ho : d % 2 = 1)
    (hs : Squarefree d) : covered d := by
  have ns (a : ℕ) (ha : 1 < a) : ¬ a*a ∣ d := by
    intro h
    have := Nat.isUnit_iff.mp (hs a h)
    omega
  have ht : d ∈ [301,303,305,307,309,311,313,317,319,321,323,327,329,331,335,337,339,341,345,347,349,353,355,357,359,365,367,371,373,377,379,381,383,385,389,391,393,395,397,399,401,403,407,409,411,413,415,417,419,421,427,429,431,433,435,437,439,443,445,447,449,451,453,455,457,461,463,465,467,469,471,473,479,481,483,485,487,489,491,493,497,499,501,503,505,509,511,515,517,519,521,523,527,533,535,537,541,543,545,547,551,553,555,557,559,561,563,565,569,571,573,577,579,581,583,587,589,591,593,595,597,599] := small_indices ⟨d,by omega⟩ hd ho
    (ns 3 (by decide)) (ns 5 (by decide)) (ns 7 (by decide)) (ns 11 (by decide))
    (ns 13 (by decide)) (ns 17 (by decide)) (ns 19 (by decide)) (ns 23 (by decide))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact table_301
  · exact table_303
  · exact table_305
  · exact table_307
  · exact table_309
  · exact table_311
  · exact table_313
  · exact table_317
  · exact table_319
  · exact table_321
  · exact table_323
  · exact table_327
  · exact table_329
  · exact table_331
  · exact table_335
  · exact table_337
  · exact table_339
  · exact table_341
  · exact table_345
  · exact table_347
  · exact table_349
  · exact table_353
  · exact table_355
  · exact table_357
  · exact table_359
  · exact table_365
  · exact table_367
  · exact table_371
  · exact table_373
  · exact table_377
  · exact table_379
  · exact table_381
  · exact table_383
  · exact table_385
  · exact table_389
  · exact table_391
  · exact table_393
  · exact table_395
  · exact table_397
  · exact table_399
  · exact table_401
  · exact table_403
  · exact table_407
  · exact table_409
  · exact table_411
  · exact table_413
  · exact table_415
  · exact table_417
  · exact table_419
  · exact table_421
  · exact table_427
  · exact table_429
  · exact table_431
  · exact table_433
  · exact table_435
  · exact table_437
  · exact table_439
  · exact table_443
  · exact table_445
  · exact table_447
  · exact table_449
  · exact table_451
  · exact table_453
  · exact table_455
  · exact table_457
  · exact table_461
  · exact table_463
  · exact table_465
  · exact table_467
  · exact table_469
  · exact table_471
  · exact table_473
  · exact table_479
  · exact table_481
  · exact table_483
  · exact table_485
  · exact table_487
  · exact table_489
  · exact table_491
  · exact table_493
  · exact table_497
  · exact table_499
  · exact table_501
  · exact table_503
  · exact table_505
  · exact table_509
  · exact table_511
  · exact table_515
  · exact table_517
  · exact table_519
  · exact table_521
  · exact table_523
  · exact table_527
  · exact table_533
  · exact table_535
  · exact table_537
  · exact table_541
  · exact table_543
  · exact table_545
  · exact table_547
  · exact table_551
  · exact table_553
  · exact table_555
  · exact table_557
  · exact table_559
  · exact table_561
  · exact table_563
  · exact table_565
  · exact table_569
  · exact table_571
  · exact table_573
  · exact table_577
  · exact table_579
  · exact table_581
  · exact table_583
  · exact table_587
  · exact table_589
  · exact table_591
  · exact table_593
  · exact table_595
  · exact table_597
  · exact table_599

end OMA.SmallOddOrders

namespace OMA.SmallOddOrders

open Zsqrtd

lemma no_short {d c e u : ℕ} [IsDomain (Quad d)] {b : ℤ} {I : Ideal (Quad d)}
    (hd : 0 < d) (hi : represents I c b)
    (hp : (Ideal.span {(2 : Quad d), ⟨2, (u : ℤ)⟩}) ^ 2 = Ideal.span {2})
    (ha : Ideal.span {(2 : Quad d), ⟨2, (u : ℤ)⟩} * I ^ e = Ideal.span {⟨2, (u : ℤ)⟩})
    {x y k j : ℤ} (hc : Odd c) (hx : 2 ∣ x)
    (hN : x * x + 2 * (d : ℤ) * y * y = 2 * (c : ℤ) ^ e * k)
    (hv : chain d c b e x (-y) = true) (hs : k < 2 * (d : ℤ))
    (hj : j ^ 2 < k) (hj' : k < (j + 1) ^ 2) : False := by
  let P : Ideal (Quad d) := Ideal.span {(2 : Quad d), ⟨2, (u : ℤ)⟩}
  let J := lattice d c b
  let A := P * J ^ e
  let z : Quad d := ⟨x, y⟩
  have htwo : (2 : Quad d) ≠ 0 := by simp
  have hnz : (2 : Quad d) * (c : Quad d) ^ e ≠ 0 :=
    mul_ne_zero htwo (pow_ne_zero e (nonzero_scalar hc.pos))
  obtain ⟨w, hw0, hw⟩ := hi.1
  have hprod : (P * I ^ e) * A = Ideal.span {(2 : Quad d) * w ^ e} := by
    dsimp only [A]
    rw [mul_mul_mul_comm, ← sq, ← mul_pow, show P ^ 2 = _ from hp,
      show I * J = _ from hw, Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton]
  obtain ⟨δ, hδ⟩ := principal_cancel (mul_ne_zero htwo (pow_ne_zero e hw0)) hprod
    ⟨⟨2, (u : ℤ)⟩, ha⟩
  have hAA : A * conjugate A = Ideal.span {(2 : Quad d) * (c : Quad d) ^ e} := by
    have hf : conjugate P = P := fixed_two _ _
    dsimp only [A]
    rw [conj_mul, hf, conj_pow, mul_mul_mul_comm, ← sq, ← mul_pow, show P ^ 2 = _ from hp,
      show J * conjugate J = _ from hi.2, Ideal.span_singleton_pow,
      Ideal.span_singleton_mul_span_singleton]
  have hδ0 : δ ≠ 0 := by
    intro hz
    rw [hδ, hz, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.bot_mul] at hAA
    exact hnz (Ideal.span_singleton_eq_bot.mp hAA.symm)
  have hsN : Ideal.span {(δ.norm : Quad d)} = Ideal.span {(2 : Quad d) * (c : Quad d) ^ e} := by
    rw [Zsqrtd.norm_eq_mul_conj, ← Ideal.span_singleton_mul_span_singleton,
      ← conj_one, ← hδ]
    exact hAA
  have hn : 0 < (2 : ℤ) * (c : ℤ) ^ e :=
    mul_pos (by norm_num) (pow_pos (by exact_mod_cast hc.pos) _)
  have hnorm : δ.norm = 2 * (c : ℤ) ^ e := by
    have hn_cast : ((2 * (c : ℤ) ^ e : ℤ) : Quad d) = 2 * (c : Quad d) ^ e := by
      push_cast; rfl
    obtain ⟨v, huv⟩ := Ideal.span_singleton_eq_span_singleton.mp hsN.symm
    rw [← hn_cast] at huv
    rcases sign_unit (by omega : -(2 * (d : ℤ)) ≤ -2) v with h | h
    · rw [h, mul_one] at huv
      simpa only [Zsqrtd.re_intCast] using (congrArg Zsqrtd.re huv).symm
    · rw [h, mul_neg_one] at huv
      have heq : δ.norm = -(2 * (c : ℤ) ^ e) := by
        simpa only [Zsqrtd.re_neg, Zsqrtd.re_intCast] using (congrArg Zsqrtd.re huv).symm
      have hnonneg := Zsqrtd.norm_nonneg (by omega : -(2 * (d : ℤ)) ≤ 0) δ
      linarith only [hn, heq, hnonneg]
  have hco : IsCoprime (c : Quad d) 2 := by
    have hc' := (hc.coprime_two_right.isCoprime).map (Int.castRingHom (Quad d))
    simpa using hc'
  have hbound : Ideal.span {star z} * A ≤ Ideal.span {(2 : Quad d) * (c : Quad d) ^ e} := by
    have h2 : Ideal.span {star z} * A ≤ Ideal.span {(2 : Quad d)} := by
      dsimp only [A]
      rw [← mul_assoc]
      exact Ideal.mul_le_left.trans (even_multiple hx u)
    have hC : Ideal.span {star z} * A ≤ Ideal.span {(c : Quad d) ^ e} := by
      dsimp only [A]
      rw [mul_comm P, ← mul_assoc]
      exact Ideal.mul_le_left.trans (chain_bound hv)
    intro r hr
    apply Ideal.mem_span_singleton.mpr
    exact (show IsCoprime (2 : Quad d) ((c : Quad d) ^ e) from hco.symm.pow_right).mul_dvd
      (Ideal.mem_span_singleton.mp (h2 hr)) (Ideal.mem_span_singleton.mp (hC hr))
  have hle : Ideal.span {star z} ≤ Ideal.span {star δ} := by
    apply (Ideal.span_singleton_mul_right_mono hδ0).mp
    calc
      Ideal.span {δ} * Ideal.span {star z} = Ideal.span {star z} * A := by
        rw [hδ]
        exact mul_comm _ _
      _ ≤ Ideal.span {(2 : Quad d) * (c : Quad d) ^ e} := hbound
      _ = Ideal.span {δ} * Ideal.span {star δ} := by
        rw [Ideal.span_singleton_mul_span_singleton, ← Zsqrtd.norm_eq_mul_conj, hsN]
  have hmem : star z ∈ Ideal.span {star δ} := hle (Ideal.subset_span (by simp))
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
  let η := star q
  have heq : z = δ * η := by
    simpa [η, star_mul, mul_comm] using congrArg star hq
  have hzN : z.norm = 2 * (c : ℤ) ^ e * k := by
    dsimp [z, Zsqrtd.norm_def]
    linarith only [hN]
  have hk : η.norm = k := by
    rw [heq, Zsqrtd.norm_mul, hnorm] at hzN
    exact mul_left_cancel₀ (ne_of_gt hn) hzN
  change η.re * η.re - (-(2 * (d : ℤ))) * η.im * η.im = k at hk
  have him : η.im = 0 := by
    by_contra hne
    have him2 : 1 ≤ η.im ^ 2 := by
      have := sq_pos_of_ne_zero hne
      omega
    have hlarge := mul_le_mul_of_nonneg_left him2 (show 0 ≤ 2 * (d : ℤ) by positivity)
    nlinarith only [hk, hs, hlarge, sq_nonneg η.re]
  rw [him] at hk
  have hsq : η.re ^ 2 = k := by linarith only [hk]
  have hj0 : 0 ≤ j := by
    by_contra! hneg
    have hjneg : j ≤ -1 := by omega
    nlinarith only [hj, hj', hjneg]
  by_cases hqj : |η.re| ≤ j
  · have H : |η.re| ^ 2 ≤ j ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hqj 2
    rw [sq_abs, hsq] at H
    exact (not_le_of_gt hj) H
  · have hqj' : j + 1 ≤ |η.re| := by omega
    have H : (j + 1) ^ 2 ≤ |η.re| ^ 2 := pow_le_pow_left₀ (by omega) hqj' 2
    rw [sq_abs, hsq] at H
    exact (not_le_of_gt hj') H

end OMA.SmallOddOrders

namespace OMA.SmallOddOrders

def tiny (d c : ℕ) (b : ℤ) (e : ℕ) : Prop :=
  ∃ (C : ℕ) (B t x y k j : ℤ),
    ((C = c ∧ B = b) ∨ (B = -(b + c * t) ∧ (b + c * t) ^ 2 + 2 * (d : ℤ) = (c : ℤ) * C)) ∧
    C % 2 = 1 ∧ (2 : ℤ) ∣ x ∧ x * x + 2 * (d : ℤ) * y * y = 2 * (C : ℤ) ^ e * k ∧
    chain d C B e x (-y) = true ∧ k < 2 * (d : ℤ) ∧ j ^ 2 < k ∧ k < (j + 1) ^ 2

lemma no_tiny {d c e u : ℕ} [IsDomain (Quad d)] {b : ℤ} {I : Ideal (Quad d)}
    (hd : 0 < d) (hi : represents I c b)
    (hp : (Ideal.span {(2 : Quad d), ⟨2, (u : ℤ)⟩}) ^ 2 = Ideal.span {2})
    (ha : Ideal.span {(2 : Quad d), ⟨2, (u : ℤ)⟩} * I ^ e = Ideal.span {⟨2, (u : ℤ)⟩})
    (hw : tiny d c b e) : False := by
  obtain ⟨C, B, t, x, y, k, j, hm, hC, hx, hN, hv, hs, hj, hj'⟩ := hw
  have hodd : Odd C := Nat.odd_iff.mpr hC
  have hr : represents I C B := by
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, h⟩
    · exact hi
    · exact swap_rep (shift_rep hi t) hodd.pos h
  exact no_short hd hr hp ha hodd hx hN hv hs hj hj'

section

set_option maxRecDepth 4096 in
lemma ex_457_5_pos : tiny 457 5 1 9 := by
  refine ⟨5, 1, 0, (-6474), (-229), 23, 4, ?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
lemma ex_457_5_neg : tiny 457 5 (-1) 9 := by
  refine ⟨5, (-1), 0, (-6474), 229, 23, 4, ?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
lemma ex_457_10_pos : tiny 457 10 4 9 := by
  refine ⟨95, 6, (-1), 5295857976, 32160721, 23, 4, ?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
lemma ex_457_10_neg : tiny 457 10 (-4) 9 := by
  refine ⟨95, (-6), 1, 5295857976, (-32160721), 23, 4, ?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
lemma ex_457_13_pos : tiny 457 13 3 9 := by
  refine ⟨13, 3, 0, (-291682), (-20991), 23, 4, ?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
lemma ex_457_13_neg : tiny 457 13 (-3) 9 := by
  refine ⟨13, (-3), 0, (-291682), 20991, 23, 4, ?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
lemma ex_457_15_pos : tiny 457 15 4 9 := by
  refine ⟨85, (-19), 1, 2499212114, (-69448581), 23, 4, ?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
lemma ex_457_15_neg : tiny 457 15 (-4) 9 := by
  refine ⟨85, 19, (-1), 2499212114, 69448581, 23, 4, ?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
lemma ex_457_26_pos : tiny 457 26 10 9 := by
  refine ⟨85, (-36), 1, (-3260133566), (-5324139), 23, 4, ?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
lemma ex_457_26_neg : tiny 457 26 (-10) 9 := by
  refine ⟨85, 36, (-1), (-3260133566), 5324139, 23, 4, ?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
lemma ex_457_30_pos : tiny 457 30 4 9 := by
  refine ⟨31, (-4), 0, (-33955496), 263055, 23, 4, ?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
lemma ex_457_30_neg : tiny 457 30 (-4) 9 := by
  refine ⟨31, 4, 0, (-33955496), (-263055), 23, 4, ?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
lemma ex_535_3_pos : tiny 535 3 1 9 := by
  refine ⟨373, (-7), 2, (-1154787971750), 7737140703, 5, 2, ?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
lemma ex_535_3_neg : tiny 535 3 (-1) 9 := by
  refine ⟨373, 7, (-2), (-1154787971750), (-7737140703), 5, 2, ?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
lemma ex_535_6_pos : tiny 535 6 2 9 := by
  refine ⟨179, (-2), 0, 54515935390, (-865318602), 10, 3, ?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
lemma ex_535_6_neg : tiny 535 6 (-2) 9 := by
  refine ⟨179, 2, 0, 54515935390, 865318602, 10, 3, ?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
lemma ex_535_13_pos : tiny 535 13 3 9 := by
  refine ⟨13, 3, 0, (-325610), (-147), 5, 2, ?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
lemma ex_535_13_neg : tiny 535 13 (-3) 9 := by
  refine ⟨13, (-3), 0, (-325610), 147, 5, 2, ?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
lemma ex_535_21_pos : tiny 535 21 1 9 := by
  refine ⟨139, (-43), 2, (-18956883450), (-161880782), 10, 3, ?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
lemma ex_535_21_neg : tiny 535 21 (-1) 9 := by
  refine ⟨139, 43, (-2), (-18956883450), 161880782, 10, 3, ?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
lemma ex_535_26_pos : tiny 535 26 10 9 := by
  refine ⟨91, (-36), 1, (-2727880950), 32313614, 10, 3, ?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
lemma ex_535_26_neg : tiny 535 26 (-10) 9 := by
  refine ⟨91, 36, (-1), (-2727880950), (-32313614), 10, 3, ?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
lemma ex_535_35_pos : tiny 535 35 15 9 := by
  refine ⟨35, 15, 0, 26025000, 321875, 5, 2, ?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
lemma ex_535_35_neg : tiny 535 35 (-15) 9 := by
  refine ⟨35, (-15), 0, 26025000, (-321875), 5, 2, ?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
lemma ex_583_3_pos : tiny 583 3 1 9 := by
  refine ⟨389, (-1), 0, 1924173167268, 25941816683, 11, 3, ?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
lemma ex_583_3_neg : tiny 583 3 (-1) 9 := by
  refine ⟨389, 1, 0, 1924173167268, (-25941816683), 11, 3, ?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
lemma ex_583_5_pos : tiny 583 5 2 9 := by
  refine ⟨5, 2, 0, (-5808), (-89), 11, 3, ?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
lemma ex_583_5_neg : tiny 583 5 (-2) 9 := by
  refine ⟨5, (-2), 0, (-5808), 89, 11, 3, ?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
lemma ex_583_6_pos : tiny 583 6 2 9 := by
  refine ⟨205, (-8), 1, (-54740554242), 4643172814, 22, 4, ?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
lemma ex_583_6_neg : tiny 583 6 (-2) 9 := by
  refine ⟨205, 8, (-1), (-54740554242), (-4643172814), 22, 4, ?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
lemma ex_583_10_pos : tiny 583 10 2 9 := by
  refine ⟨131, (-12), 1, (-8334282682), 607593900, 22, 4, ?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
lemma ex_583_10_neg : tiny 583 10 (-2) 9 := by
  refine ⟨131, 12, (-1), (-8334282682), (-607593900), 22, 4, ?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
lemma ex_583_13_pos : tiny 583 13 2 9 := by
  refine ⟨13, 2, 0, 425634, 15646, 22, 4, ?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
lemma ex_583_13_neg : tiny 583 13 (-2) 9 := by
  refine ⟨13, (-2), 0, 425634, (-15646), 22, 4, ?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
lemma ex_583_26_pos : tiny 583 26 2 9 := by
  refine ⟨67, 24, (-1), 770037730, 2188707, 11, 3, ?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
lemma ex_583_26_neg : tiny 583 26 (-2) 9 := by
  refine ⟨67, (-24), 1, 770037730, (-2188707), 11, 3, ?_⟩
  decide +kernel

end

end OMA.SmallOddOrders

namespace OMA.SmallOddOrders

section Residue
open Zsqrtd

def powMod (d m : ℕ) (x y : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | n+1 =>
    let t := powMod d m x y n
    ((t.1*x + (-(2*(d:ℤ)))*t.2*y) % (m:ℤ),
      (t.1*y+t.2*x) % (m:ℤ))

lemma powMod_mod {d m : ℕ} (η : Quad d) {x y : ℤ}
    (hx : x ≡ η.re [ZMOD (m:ℤ)]) (hy : y ≡ η.im [ZMOD (m:ℤ)]) (n : ℕ) :
    (powMod d m x y n).1 ≡ (η^n).re [ZMOD (m:ℤ)] ∧
    (powMod d m x y n).2 ≡ (η^n).im [ZMOD (m:ℤ)] := by
  induction n with
  | zero => simp [powMod]
  | succ n ih =>
    simp only [powMod,pow_succ,Zsqrtd.re_mul,Zsqrtd.im_mul]
    constructor
    · exact (Int.mod_modEq _ _).trans ((ih.1.mul hx).add
        ((ih.2.mul_left (-(2*(d:ℤ)))).mul hy))
    · exact (Int.mod_modEq _ _).trans ((ih.1.mul hy).add (ih.2.mul hx))

def witness (d c : ℕ) (b : ℤ) (e : ℕ) : Prop :=
  ∃ (m C : ℕ) (B t x y : ℤ), 0 < m ∧
    ((C=c ∧ B=b) ∨ (B= -(b+c*t) ∧ (b+c*t)^2 + 2*(d:ℤ) = (c:ℤ)*C)) ∧
    C%2=1 ∧ (2:ℤ) ∣ x ∧ x*x+2*(d:ℤ)*y*y=2*(C:ℤ)^e ∧
    chain d C B e x (-y) = true ∧
    ∀ i j : Fin m,
      let r := powMod d m i.val j.val e
      (x*r.1+ (-(2*(d:ℤ)))*(-y)*r.2) % (m:ℤ) ≠
        (x*x+2*(d:ℤ)*y*y) % (m:ℤ)

private def residueIndex (m : ℕ) (hm : 0 < m) (x : ℤ) : Fin m :=
  ⟨(x % (m:ℤ)).toNat, by
    have hpos : 0 < (m:ℤ) := by exact_mod_cast hm
    have hnonneg := Int.emod_nonneg x (ne_of_gt hpos)
    have hlt := Int.emod_lt_of_pos x hpos
    omega⟩

private lemma residueIndex_modEq (m : ℕ) (hm : 0 < m) (x : ℤ) :
    ((residueIndex m hm x).val:ℤ) ≡ x [ZMOD (m:ℤ)] := by
  have hpos : 0 < (m:ℤ) := by exact_mod_cast hm
  change ((x % (m:ℤ)).toNat:ℤ) ≡ x [ZMOD (m:ℤ)]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg x (ne_of_gt hpos))]
  exact Int.mod_modEq _ _

lemma no_witness {d c e u : ℕ} [IsDomain (Quad d)] {b : ℤ} {I : Ideal (Quad d)}
    (hd : 0 < d) (he : Odd e) (hi : represents I c b)
    (hp : (Ideal.span {(2:Quad d),⟨2,(u:ℤ)⟩})^2 = Ideal.span {2})
    (ha : Ideal.span {(2:Quad d),⟨2,(u:ℤ)⟩} * I^e = Ideal.span {⟨2,(u:ℤ)⟩})
    (hw : witness d c b e) : False := by
  obtain ⟨m,C,B,t,x,y,hmPos,hm,hC,hx,hN,hv,ht⟩ := hw
  have hodd : Odd C := Nat.odd_iff.mpr hC
  have hr : represents I C B := by
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,h⟩
    · exact hi
    · exact swap_rep (shift_rep hi t) hodd.pos h
  have hj := verify_ram hodd hr hx hN hv hp
  obtain ⟨η,hη⟩ := real_identity hd he hr hp ha hj
  let i := residueIndex m hmPos η.re
  let j := residueIndex m hmPos η.im
  have hmod := powMod_mod η (residueIndex_modEq m hmPos η.re)
    (residueIndex_modEq m hmPos η.im) e
  have hreal : x*(η^e).re + (-(2*(d:ℤ)))*(-y)*(η^e).im =
      x*x+2*(d:ℤ)*y*y := by
    rw [Zsqrtd.re_mul,Zsqrtd.star_mk,Zsqrtd.norm_def] at hη
    dsimp only at hη
    linarith only [hη]
  apply ht i j
  have hh := (hmod.1.mul_left x).add (hmod.2.mul_left ((-(2*(d:ℤ)))*(-y)))
  rw [hreal] at hh
  exact hh

end Residue

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_443_11_pos : witness 443 11 (4) 9 := by
  refine ⟨27,11,(4),(0),(17716),(2229),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_443_11_neg : witness 443 11 (-4) 9 := by
  refine ⟨27,11,(-4),(0),(17716),(-2229),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_443_19_pos : witness 443 19 (8) 9 := by
  refine ⟨27,19,(8),(0),(655412),(15607),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_443_19_neg : witness 443 19 (-8) 9 := by
  refine ⟨27,19,(-8),(0),(655412),(-15607),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_457_6_pos : witness 457 6 (2) 9 := by
  refine ⟨9,163,(-8),(1),(7156799070),(348848917),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_457_6_neg : witness 457 6 (-2) 9 := by
  refine ⟨9,163,(8),(-1),(7156799070),(-348848917),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_457_18_pos : witness 457 18 (2) 9 := by
  refine ⟨9,73,(-20),(1),(190561776),(9438815),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_457_18_neg : witness 457 18 (-2) 9 := by
  refine ⟨9,73,(20),(-1),(190561776),(-9438815),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_457_25_pos : witness 457 25 (6) 9 := by
  refine ⟨9,25,(6),(0),(-2493264),(-39319),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_457_25_neg : witness 457 25 (-6) 9 := by
  refine ⟨9,25,(-6),(0),(-2493264),(39319),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_509_7_pos : witness 509 7 (2) 9 := by
  refine ⟨9,7,(2),(0),(2654),(-269),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_509_7_neg : witness 509 7 (-2) 9 := by
  refine ⟨9,7,(-2),(0),(2654),(269),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_509_13_pos : witness 509 13 (3) 9 := by
  refine ⟨9,13,(3),(0),(-145268),(323),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_509_13_neg : witness 509 13 (-3) 9 := by
  refine ⟨9,13,(-3),(0),(-145268),(-323),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_509_22_pos : witness 509 22 (4) 9 := by
  refine ⟨9,47,(-4),(0),(-10955934),(-1442489),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_509_22_neg : witness 509 22 (-4) 9 := by
  refine ⟨9,47,(4),(0),(-10955934),(1442489),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_535_7_pos : witness 535 7 (1) 9 := by
  refine ⟨9,7,(1),(0),(8328),(103),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_535_7_neg : witness 535 7 (-1) 9 := by
  refine ⟨9,7,(-1),(0),(8328),(-103),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_535_15_pos : witness 535 15 (5) 9 := by
  refine ⟨9,73,(-5),(0),(323877666),(3464969),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_535_15_neg : witness 535 15 (-5) 9 := by
  refine ⟨9,73,(5),(0),(323877666),(-3464969),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_535_18_pos : witness 535 18 (8) 9 := by
  refine ⟨9,97,(-26),(1),(-922893258),(24999629),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_535_18_neg : witness 535 18 (-8) 9 := by
  refine ⟨9,97,(26),(-1),(-922893258),(-24999629),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_583_18_pos : witness 583 18 (2) 9 := by
  refine ⟨9,65,(-2),(0),(38565194),(-5852427),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_583_18_neg : witness 583 18 (-2) 9 := by
  refine ⟨9,65,(2),(0),(38565194),(5852427),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_583_30_pos : witness 583 30 (8) 9 := by
  refine ⟨9,41,(-8),(0),(3814574),(740991),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_583_30_neg : witness 583 30 (-8) 9 := by
  refine ⟨9,41,(8),(0),(3814574),(-740991),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_583_33_pos : witness 583 33 (11) 9 := by
  refine ⟨9,215,(-77),(2),(31255884112),(919729479),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_583_33_neg : witness 583 33 (-11) 9 := by
  refine ⟨9,215,(77),(-2),(31255884112),(-919729479),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_587_5_pos : witness 587 5 (1) 15 := by
  refine ⟨25,259,(-11),(2),(-1246789096528274168),(37050891419000449),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_587_5_neg : witness 587 5 (-1) 15 := by
  refine ⟨25,259,(11),(-2),(-1246789096528274168),(-37050891419000449),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_587_11_pos : witness 587 11 (5) 15 := by
  refine ⟨25,11,(5),(0),(-90458176),(-382557),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_587_11_neg : witness 587 11 (-5) 15 := by
  refine ⟨25,11,(-5),(0),(-90458176),(382557),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_587_34_pos : witness 587 34 (4) 15 := by
  refine ⟨25,77,(-38),(1),(-192911171583506),(-1444240494525),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_587_34_neg : witness 587 34 (-4) 15 := by
  refine ⟨25,77,(38),(-1),(-192911171583506),(1444240494525),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_587_35_pos : witness 587 35 (11) 15 := by
  refine ⟨25,37,(-11),(0),(752355633550),(-9268544033),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_587_35_neg : witness 587 35 (-11) 15 := by
  refine ⟨25,37,(11),(0),(752355633550),(9268544033),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_461_7_pos : witness 461 7 (3) 9 := by
  refine ⟨27,7,(3),(0),(5458),(235),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_461_7_neg : witness 461 7 (-3) 9 := by
  refine ⟨27,7,(-3),(0),(5458),(-235),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_461_13_pos : witness 461 13 (1) 9 := by
  refine ⟨19,13,(1),(0),(122864),(2575),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_461_13_neg : witness 461 13 (-1) 9 := by
  refine ⟨19,13,(-1),(0),(122864),(-2575),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_461_31_pos : witness 461 31 (15) 9 := by
  refine ⟨19,31,(15),(0),(-5048330),(-172369),?_⟩
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma ex_461_31_neg : witness 461 31 (-15) 9 := by
  refine ⟨19,31,(-15),(0),(-5048330),(172369),?_⟩
  decide +kernel

end OMA.SmallOddOrders

namespace OMA.SmallOddOrders
open Zsqrtd

private lemma trace_in_lattice {d c e u : ℕ} [IsDomain (Quad d)] {b : ℤ}
    {I : Ideal (Quad d)} (hd : 0 < d) (he : Odd e) (hi : represents I c b)
    (hp : (Ideal.span {(2:Quad d),⟨2,(u:ℤ)⟩})^2 = Ideal.span {2})
    (ha : Ideal.span {(2:Quad d),⟨2,(u:ℤ)⟩} * I^e = Ideal.span {⟨2,(u:ℤ)⟩})
    {δ : Quad d}
    (hj : Ideal.span {(2:Quad d),⟨2,(u:ℤ)⟩} * (lattice d c b)^e = Ideal.span {δ}) :
    ∃ η : Quad d, η ∈ lattice d c b ∧ (star δ * η^e).re = δ.norm := by
  let P : Ideal (Quad d) := Ideal.span {(2:Quad d),⟨2,(u:ℤ)⟩}
  let J := lattice d c b
  let α : Quad d := ⟨2,u⟩
  obtain ⟨w,_,hw⟩ := hi.1
  have hwJ : w ∈ J := by
    have hm : w ∈ I * J := by rw [show I * J = _ from hw]; exact Ideal.subset_span (by simp)
    exact Ideal.mul_le_right hm
  have hh : Ideal.span {α*δ} = Ideal.span {2*w^e} := by
    rw [← Ideal.span_singleton_mul_span_singleton,← show P * I^e = Ideal.span {α} from ha,
      ← show P * J^e = _ from hj,mul_mul_mul_comm,← sq,← mul_pow,
      show P^2=_ from hp,show I*J = _ from hw,Ideal.span_singleton_pow,
      Ideal.span_singleton_mul_span_singleton]
  obtain ⟨v,hv⟩ := Ideal.span_singleton_eq_span_singleton.mp hh.symm
  have ht : ∃ η : Quad d, η ∈ J ∧ 2*η^e = α*δ := by
    rcases sign_unit (by omega : -(2*(d:ℤ)) ≤ -2) v with h|h
    · rw [h,mul_one] at hv
      exact ⟨w,hwJ,hv⟩
    · rw [h,mul_neg_one] at hv
      exact ⟨-w,J.neg_mem hwJ,by rw [he.neg_pow,mul_neg,hv]⟩
  obtain ⟨η,hηJ,hη⟩ := ht
  have hh' : (2:Quad d)*(star δ*η^e) = α*(δ.norm:Quad d) := by
    rw [Zsqrtd.norm_eq_mul_conj,← mul_assoc α δ (star δ),← hη]
    ring
  have hh'' := congrArg Zsqrtd.re hh'
  refine ⟨η,hηJ,?_⟩
  rw [Zsqrtd.re_mul,Zsqrtd.re_mul α,Zsqrtd.im_intCast,Zsqrtd.re_intCast,
    Zsqrtd.re_ofNat,Zsqrtd.im_ofNat,show α.re=2 from rfl] at hh''
  norm_num only [Nat.cast_ofNat,mul_zero,zero_mul,add_zero] at hh''
  linarith only [hh'']

set_option maxHeartbeats 1000000 in
private lemma lattice443_coordinates {b : ℤ} (hb : b = 2 ∨ b = -2)
    {η : Quad 443} (hη : η ∈ lattice 443 5 b) :
    ∃ h j : ℤ, η = ⟨5*h+b*j,j⟩ := by
  unfold lattice at hη
  obtain ⟨r,s,rfl⟩ := Ideal.mem_span_pair.mp hη
  refine ⟨r.re-b*r.im-178*s.im,(r*(5:Quad 443)+s*⟨b,1⟩).im,?_⟩
  ext
  · rcases hb with rfl|rfl <;> norm_num [re_add,im_add,re_mul,im_mul] <;> ring
  · rfl

private def cubic443 (h j : ℤ) : ℤ :=
  -101*h^3+33*h^2*j+378*h*j^2+74*j^3

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private lemma trace443_polynomial (h j : ℤ) :
    let H := h^3+36*h^2*j-78*h*j^2-448*j^3
    let J := -2*h^3+3*h^2*j+216*h*j^2+22*j^3
    (star (⟨1506,43⟩ : Quad 443) *
      (⟨5*h+2*j,j⟩ : Quad 443)^9).re = 3906250 * cubic443 H J := by
  have hpow (z : Quad 443) : z^9 = (z^3)^3 := by rw [← pow_mul]
  have hcube (x y : ℤ) : (⟨x,y⟩ : Quad 443)^3 =
      (⟨x^3-2658*x*y^2,3*x^2*y-886*y^3⟩ : Quad 443) := by
    ext <;> norm_num [pow_succ,re_mul,im_mul] <;> ring
  dsimp only
  rw [hpow,hcube,hcube]
  norm_num [cubic443,Zsqrtd.star_mk,re_mul]
  ring

private lemma trace443_neg (h j : ℤ) :
    (star (⟨1506,-43⟩ : Quad 443) *
      (⟨5*h+(-2)*j,j⟩ : Quad 443)^9).re =
    (star (⟨1506,43⟩ : Quad 443) *
      (⟨5*h+2*(-j),-j⟩ : Quad 443)^9).re := by
  let z : Quad 443 := ⟨5*h+(-2)*j,j⟩
  let w : Quad 443 := ⟨1506,-43⟩
  have hz : star z = (⟨5*h+2*(-j),-j⟩ : Quad 443) := by
    ext <;> simp [z,Zsqrtd.star_mk]
  have hw : star w = (⟨1506,43⟩ : Quad 443) := by
    norm_num [w,Zsqrtd.star_mk]
  change (star w * z^9).re = _
  rw [← hw, ← hz, star_star]
  have hs : star (star w * z^9) = w * (star z)^9 := by
    simp [star_mul,star_pow,mul_comm]
  rw [← hs]
  rfl

private lemma trace443_false (h j : ℤ)
    (htrace : (star (⟨1506,43⟩ : Quad 443) *
      (⟨5*h+2*j,j⟩ : Quad 443)^9).re = 3906250)
    (ht : ∀ h j : ℤ, -101*h^3+33*h^2*j+378*h*j^2+74*j^3 ≠ 1) :
    False := by
  rw [trace443_polynomial] at htrace
  let H := h^3+36*h^2*j-78*h*j^2-448*j^3
  let J := -2*h^3+3*h^2*j+216*h*j^2+22*j^3
  apply ht H J
  change cubic443 H J = 1
  change 3906250 * cubic443 H J = 3906250 at htrace
  omega

set_option maxRecDepth 4096 in
lemma reject443 {u : ℕ} [IsDomain (Quad 443)] {b : ℤ} {I : Ideal (Quad 443)}
    (hb : b.natAbs = 2) (hi : represents I 5 b)
    (hp : (Ideal.span {(2:Quad 443),⟨2,(u:ℤ)⟩})^2 = Ideal.span {2})
    (ha : Ideal.span {(2:Quad 443),⟨2,(u:ℤ)⟩} * I^9 = Ideal.span {⟨2,(u:ℤ)⟩})
    (ht : ∀ h j : ℤ, -101*h^3+33*h^2*j+378*h*j^2+74*j^3 ≠ 1) : False := by
  rcases (show b = 2 ∨ b = -2 by omega) with rfl|rfl
  · have hj : Ideal.span {(2:Quad 443),⟨2,(u:ℤ)⟩} * (lattice 443 5 2)^9 =
        Ideal.span {(⟨1506,43⟩ : Quad 443)} :=
      verify_ram (by decide) hi (by decide) (by decide) (by decide) hp
    obtain ⟨η,hη,hr⟩ := trace_in_lattice (by decide) (by decide) hi hp ha hj
    obtain ⟨h,j,rfl⟩ := lattice443_coordinates (.inl rfl) hη
    have hn : (⟨1506,43⟩ : Quad 443).norm = 3906250 := by
      norm_num [Zsqrtd.norm_def]
    rw [hn] at hr
    exact trace443_false h j hr ht
  · have hj : Ideal.span {(2:Quad 443),⟨2,(u:ℤ)⟩} * (lattice 443 5 (-2))^9 =
        Ideal.span {(⟨1506,-43⟩ : Quad 443)} :=
      verify_ram (by decide) hi (by decide) (by decide) (by decide) hp
    obtain ⟨η,hη,hr⟩ := trace_in_lattice (by decide) (by decide) hi hp ha hj
    obtain ⟨h,j,rfl⟩ := lattice443_coordinates (.inr rfl) hη
    have hn : (⟨1506,-43⟩ : Quad 443).norm = 3906250 := by
      norm_num [Zsqrtd.norm_def]
    rw [hn,trace443_neg] at hr
    exact trace443_false h (-j) hr ht

end OMA.SmallOddOrders

namespace OMA.UnitPacking

-- The order with basis 1, t, (t^2 - 3t - 34)/2 for t^3 = 51t + 74.
structure Cb where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq

namespace Cb

lemma eq_coords {x y : Cb} (ha : x.a=y.a) (hb : x.b=y.b) (hc : x.c=y.c) : x=y := by
  cases x
  cases y
  simp only at ha hb hc
  congr

def comp (x y : Cb) : Cb :=
  ⟨x.a*y.a + 34*x.b*y.b - 14*(x.b*y.c+x.c*y.b) + 110*x.c*y.c,
   x.a*y.b+x.b*y.a + 3*x.b*y.b + 4*(x.b*y.c+x.c*y.b) - 13*x.c*y.c,
   x.a*y.c+x.c*y.a + 2*x.b*y.b - 3*(x.b*y.c+x.c*y.b) - 4*x.c*y.c⟩

set_option maxHeartbeats 1500000 in
instance : CommMonoid Cb where
  mul := comp
  one := ⟨1,0,0⟩
  one_mul x := by change comp ⟨1,0,0⟩ x = x; apply eq_coords <;> simp [comp]
  mul_one x := by change comp x ⟨1,0,0⟩ = x; apply eq_coords <;> simp [comp]
  mul_comm x y := by change comp x y = comp y x; apply eq_coords <;> simp only [comp] <;> ring
  mul_assoc x y z := by
    change comp (comp x y) z = comp x (comp y z)
    apply eq_coords <;> simp only [comp] <;> ring

def N (x : Cb) : ℤ :=
  x.a^3 - 51*x.a*x.b^2 + 42*x.a*x.b*x.c - 165*x.a*x.c^2 + 74*x.b^3 +
    534*x.b^2*x.c - 1158*x.b*x.c^2 - 258*x.c^3

def adj (x : Cb) : Cb :=
  let y := x.a+3*x.b+4*x.c
  let z := 2*x.b-3*x.c
  let m := 4*x.b-13*x.c
  let n := x.a-3*x.b-4*x.c
  ⟨y*n-m*z,x.c*m-x.b*n,x.b*z-x.c*y⟩

lemma mul_adj (x : Cb) (h : N x = 1) : x * adj x = 1 := by
  change comp x (adj x) = ⟨1,0,0⟩
  unfold N at h
  apply eq_coords <;> simp only [comp,adj]
  · linear_combination h
  · ring
  · ring

noncomputable def ev (r : ℝ) (x : Cb) : ℝ :=
  x.a + (x.b:ℝ)*r + (x.c:ℝ)*(r^2-3*r-34)/2

lemma ev_mul {r : ℝ} (hr : r^3-51*r-74=0) (x y : Cb) :
    ev r (x*y) = ev r x * ev r y := by
  change ev r (comp x y) = _
  unfold ev comp
  push_cast
  linear_combination -(2*(x.b:ℝ)*y.c + 2*(x.c:ℝ)*y.b + (x.c:ℝ)*y.c*r - 6*(x.c:ℝ)*y.c)/4 * hr

lemma ev_pow {r : ℝ} (hr : r^3-51*r-74=0) (x : Cb) (i : ℕ) :
    ev r (x^i) = ev r x ^ i := by
  induction i with
  | zero =>
    rw [pow_zero,pow_zero]
    change ev r ⟨1,0,0⟩ = 1
    norm_num [ev]
  | succ i ih => rw [pow_succ,pow_succ,ev_mul hr,ih]

set_option maxHeartbeats 2500000 in
lemma norm_roots {r s : ℝ} (hr : r^3-51*r-74=0)
    (hs : s^2+r*s+r^2-51=0) (x : Cb) :
    ev r x * ev s x * ev (-r-s) x = (x.N:ℝ) := by
  rcases x with ⟨a,b,c⟩
  simp only [ev,N]
  push_cast
  linear_combination
    (-(2*(a:ℝ) + 2*(b:ℝ)*r + (c:ℝ)*r^2 - 3*(c:ℝ)*r - 34*(c:ℝ))*
    (-4*(a:ℝ)*c + 4*(b:ℝ)^2 - 2*(b:ℝ)*c*r - 12*(b:ℝ)*c +
     (c:ℝ)^2*r^2 - (c:ℝ)^2*r*s + 3*(c:ℝ)^2*r - (c:ℝ)^2*s^2 + 26*(c:ℝ)^2)/8) * hs +
    ((-12*(a:ℝ)*b*c + 18*(a:ℝ)*c^2 + 8*(b:ℝ)^3 - 36*(b:ℝ)^2*c +
       156*(b:ℝ)*c^2 + (c:ℝ)^3*r^3 - 51*(c:ℝ)^3*r - 106*(c:ℝ)^3)/8) * hr

lemma places : ∃ r : Fin 3 → ℝ, (∀ i, r i ^ 3 - 51*r i - 74=0) ∧
    ∀ x : Cb, ev (r 0) x * ev (r 1) x * ev (r 2) x = (x.N:ℝ) := by
  let f : ℝ → ℝ := fun x => x^3-51*x-74
  have hcont : Continuous f := by unfold f; fun_prop
  obtain ⟨r,hr,hr'⟩ := intermediate_value_Icc (show (-7:ℝ) ≤ -6 by norm_num)
    hcont.continuousOn (show (0:ℝ) ∈ Set.Icc (f (-7)) (f (-6)) by norm_num [f])
  obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc (show (7:ℝ) ≤ 8 by norm_num)
    hcont.continuousOn (show (0:ℝ) ∈ Set.Icc (f 7) (f 8) by norm_num [f])
  change r^3-51*r-74=0 at hr'
  change s^3-51*s-74=0 at hs'
  have hs2 : s^2+r*s+r^2-51=0 := by
    apply (mul_eq_zero.mp (show (s-r)*(s^2+r*s+r^2-51)=0 by
      linear_combination hs' - hr')).resolve_left
    linarith [hr.2,hs.1]
  refine ⟨![r,s,-r-s],?_,norm_roots hr' hs2⟩
  intro i
  fin_cases i
  · exact hr'
  · exact hs'
  · change (-r-s)^3-51*(-r-s)-74=0
    linear_combination hr' + (-2*r-s)*hs2

lemma n_mul (x y : Cb) : (x*y).N = x.N*y.N := by
  obtain ⟨r,h,e⟩ := places
  apply Int.cast_injective (α:=ℝ)
  rw [Int.cast_mul,← e,← e,← e,ev_mul (h 0),ev_mul (h 1),ev_mul (h 2)]
  ring

lemma n_pow (x : Cb) (h : x.N=1) (n : ℕ) : (x^n).N=1 := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [pow_succ,n_mul,ih,h,one_mul]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma inert : ∀ a b c : ZMod 19, a^3 - 51*a*b^2 + 42*a*b*c - 165*a*c^2 + 74*b^3 +
    534*b^2*c - 1158*b*c^2 - 258*c^3 = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
  decide +kernel

lemma n_zero_aux (a b c : ℤ) (h : (Cb.mk a b c).N = 0) : a=0 ∧ b=0 ∧ c=0 := by
  by_cases hz : a=0 ∧ b=0 ∧ c=0
  · exact hz
  have hm := congrArg (fun n : ℤ => (n : ZMod 19)) h
  simp only [N,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_zero] at hm
  obtain ⟨ha,hb,hc⟩ := inert _ _ _ hm
  obtain ⟨x,hx⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha
  obtain ⟨y,hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb
  obtain ⟨z,hz'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc
  norm_num at hx hy hz'
  subst a b c
  have h' : (Cb.mk x y z).N=0 := by
    simp only [N] at h ⊢
    apply mul_left_cancel₀ (show (6859:ℤ) ≠ 0 by decide)
    linear_combination h
  obtain ⟨rfl,rfl,rfl⟩ := n_zero_aux x y z h'
  simp
termination_by a.natAbs + b.natAbs + c.natAbs
decreasing_by omega

def dif (x y : Cb) : Cb := ⟨x.a-y.a,x.b-y.b,x.c-y.c⟩

lemma n_zero {x y : Cb} (h : (dif x y).N = 0) : x=y := by
  obtain ⟨ha,hb,hc⟩ := n_zero_aux _ _ _ h
  exact eq_coords (sub_eq_zero.mp ha) (sub_eq_zero.mp hb) (sub_eq_zero.mp hc)

lemma ev_dif (r : ℝ) (x y : Cb) : ev r (dif x y)=ev r x-ev r y := by
  simp only [ev,dif,Int.cast_sub]
  ring

lemma square_inj (x y : Cb) (hx : x.N=1) (hy : y.N=1) (h : x^2 = y^2) : x=y := by
  let z : Cb := ⟨-y.a,-y.b,-y.c⟩
  have hxy : dif x y * dif x z = ⟨0,0,0⟩ := by
    rw [sq,sq] at h
    change comp x x = comp y y at h
    change comp (dif x y) (dif x z) = _
    have ha := congrArg Cb.a h
    have hb := congrArg Cb.b h
    have hc := congrArg Cb.c h
    apply eq_coords <;> simp only [comp,dif,z] at ha hb hc ⊢
    · linear_combination ha
    · linear_combination hb
    · linear_combination hc
  have h0 := congrArg N hxy
  rw [n_mul] at h0
  change _ = (0:ℤ) at h0
  rcases mul_eq_zero.mp h0 with h|h
  · exact n_zero h
  have h' := n_zero h
  have hn : z.N = -y.N := by simp only [N,z]; ring
  rw [← h',hx,hy] at hn
  omega

end Cb
end OMA.UnitPacking

namespace OMA.UnitPacking.Cb

def E : Cb := ⟨1905,-280,172⟩
def F : Cb := ⟨6751,-1083,619⟩
def G (h j : ℤ) : Cb := ⟨-111*h-23*j,11*h+2*j,15*h+3*j⟩

lemma e_norm : E.N=1 := by decide +kernel
lemma f_norm : F.N=1 := by decide +kernel
lemma g_norm (h j : ℤ) (he : -101*h^3 + 33*h^2*j + 378*h*j^2 + 74*j^3 = 1) :
    (G h j).N=1 := by
  simp only [N,G]
  linear_combination he

abbrev R8 := ZMod 8 × ZMod 8 × ZMod 8
def res8 (x : Cb) : R8 := (x.a,x.b,x.c)
def m8 (x y : R8) : R8 :=
  let (a,b,c) := x
  let (p,q,r) := y
  (a*p+34*b*q-14*(b*r+c*q)+110*c*r,
   a*q+b*p+3*b*q+4*(b*r+c*q)-13*c*r,
   a*r+c*p+2*b*q-3*(b*r+c*q)-4*c*r)

lemma res8_mul (x y : Cb) : res8 (x*y) = m8 (res8 x) (res8 y) := by
  change res8 (comp x y) = _
  simp only [res8,comp,m8]
  push_cast
  rfl

def bit8 (a : R8) (i : Fin 2) : R8 := if i=0 then (1,0,0) else a

lemma res8_bit (x : Cb) (i : Fin 2) : res8 (x^i.val) = bit8 (res8 x) i := by
  fin_cases i
  · change res8 (x^0) = _
    rw [pow_zero]
    rfl
  · change res8 (x^1) = _
    rw [pow_one]
    rfl

def exceptional : List R8 :=
  [(1,0,4),(1,2,6),(7,7,1),(7,3,1),(7,5,3),(1,2,2),(5,6,4),(7,1,3),
   (5,6,0),(3,5,5),(3,1,5)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
lemma no_square : ∀ a b c : ZMod 8, m8 (a,b,c) (a,b,c) ∉ exceptional := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
lemma test8 : ∀ h j : ZMod 8, -101*h^3+33*h^2*j+378*h*j^2+74*j^3=1 →
    ∀ i k l : Fin 2, i.val=0 ∧ k.val=0 ∧ l.val=0 ∨
    m8 (m8 (bit8 (res8 E) i) (bit8 (res8 F) k))
      (bit8 (-111*h-23*j,11*h+2*j,15*h+3*j) l) ∈ exceptional := by
  decide +kernel

def triple (g : Cb) (i j k : ℕ) : Cb := E^i * F^j * g^k

lemma norm_triple {g : Cb} (hg : g.N=1) (i j k : ℕ) : (triple g i j k).N=1 := by
  rw [triple,n_mul,n_mul,n_pow _ e_norm,n_pow _ f_norm,n_pow _ hg,one_mul,one_mul]

lemma bits {h v : ℤ} (he : -101*h^3+33*h^2*v+378*h*v^2+74*v^3=1)
    (i j k : Fin 2) (q : Cb) (hs : triple (G h v) i.val j.val k.val = q^2) :
    i.val=0 ∧ j.val=0 ∧ k.val=0 := by
  have hm := congrArg (fun t : ℤ => (t:ZMod 8)) he
  push_cast at hm
  rcases test8 _ _ hm i j k with ht|ht
  · exact ht
  have hr := congrArg res8 hs
  rw [triple,sq,res8_mul,res8_mul,res8_mul,res8_bit,res8_bit,res8_bit] at hr
  have hG : res8 (G h v) = (-111*(h:ZMod 8)-23*v,11*(h:ZMod 8)+2*v,15*(h:ZMod 8)+3*v) := by
    simp [res8,G]
  rw [hG] at hr
  rw [hr] at ht
  exact (no_square _ _ _ ht).elim

lemma by_halves (g : Cb) (i j k : ℕ) : triple g i j k =
    triple g (i%2) (j%2) (k%2) * (triple g (i/2) (j/2) (k/2))^2 := by
  have hp (x : Cb) (n : ℕ) : x^n = x^(n%2) * (x^(n/2))^2 := by
    rw [← pow_mul,← pow_add,mul_comm (n/2),Nat.mod_add_div]
  unfold triple
  rw [hp E i,hp F j,hp g k,mul_pow,mul_pow]
  ac_rfl

lemma extract {r q w : Cb} (hq : q.N=1) (h : r*q^2=w^2) : r=(w*adj q)^2 := by
  rw [mul_pow,← h,mul_assoc,← mul_pow,mul_adj q hq,one_pow,mul_one]

lemma parity {h v : ℤ} (he : -101*h^3+33*h^2*v+378*h*v^2+74*v^3=1)
    (i j k : ℕ) (q : Cb) (hs : triple (G h v) i j k = q^2) :
    i%2=0 ∧ j%2=0 ∧ k%2=0 := by
  rw [by_halves] at hs
  have hw := extract (norm_triple (g_norm h v he) _ _ _) hs
  exact bits he ⟨i%2,by omega⟩ ⟨j%2,by omega⟩ ⟨k%2,by omega⟩ _ hw

lemma cancel {r x y : Cb} (hr : r.N=1) (h : r*x=r*y) : x=y := by
  have hh := congrArg (fun t => t * adj r) h
  rwa [mul_comm r x,mul_comm r y,mul_assoc,mul_assoc y,mul_adj r hr,mul_one,mul_one] at hh

lemma injective_triple {h v : ℤ} (he : -101*h^3+33*h^2*v+378*h*v^2+74*v^3=1)
    (i j k l m n : ℕ) (hs : triple (G h v) i j k = triple (G h v) l m n) :
    i=l ∧ j=m ∧ k=n := by
  by_cases hz : i+j+k+l+m+n=0
  · omega
  have hn := g_norm h v he
  have hsq : triple (G h v) (i+l) (j+m) (k+n) = (triple (G h v) l m n)^2 := by
    rw [sq]
    conv => rhs; lhs; rw [← hs]
    unfold triple
    rw [pow_add,pow_add,pow_add]
    ac_rfl
  obtain ⟨hi,hj,hk⟩ := parity he _ _ _ _ hsq
  rw [by_halves,by_halves _ l m n,show i%2=l%2 by omega,
    show j%2=m%2 by omega,show k%2=n%2 by omega] at hs
  have heq := cancel (norm_triple hn _ _ _) hs
  have hh := square_inj _ _ (norm_triple hn _ _ _) (norm_triple hn _ _ _) heq
  obtain ⟨hi',hj',hk'⟩ := injective_triple he (i/2) (j/2) (k/2) (l/2) (m/2) (n/2) hh
  omega
termination_by i+j+k+l+m+n
decreasing_by omega

end OMA.UnitPacking.Cb


namespace OMA.UnitPacking

private abbrev Exponents := ℕ × ℕ × ℕ

private def linear {α : Type} (x y z : α → ℝ) (p : Exponents) (t : α) : ℝ :=
  (p.1 : ℝ) * x t + (p.2.1 : ℝ) * y t + (p.2.2 : ℝ) * z t

/-- Colliding unit-width bins in two coordinates give a nontrivial pair of triples. -/
private theorem packLinear (x y z : Fin 2 → ℝ) :
    ∃ p q : Exponents, p ≠ q ∧ ∀ t, |linear x y z p t - linear x y z q t| < 1 := by
  obtain ⟨K, hK⟩ := exists_nat_gt
    (|x 0| + |y 0| + |z 0| + (|x 1| + |y 1| + |z 1|))
  have hs (t : Fin 2) : |x t| + |y t| + |z t| ≤ (K : ℝ) := by
    fin_cases t
    · change |x 0| + |y 0| + |z 0| ≤ (K : ℝ)
      linarith only [hK, abs_nonneg (x 1), abs_nonneg (y 1), abs_nonneg (z 1)]
    · change |x 1| + |y 1| + |z 1| ≤ (K : ℝ)
      linarith only [hK, abs_nonneg (x 0), abs_nonneg (y 0), abs_nonneg (z 0)]
  let L : ℕ := 2 * K + 1
  let N : ℕ := L * L + 1
  have hN : 0 < N := by simp [N]
  let toExponents (p : Fin N × Fin N × Fin N) : Exponents := (p.1, p.2.1, p.2.2)
  have hbounded (p : Fin N × Fin N × Fin N) (t : Fin 2) :
      |linear x y z (toExponents p) t| ≤ (N : ℝ) * K := by
    have hi : ((p.1 : ℕ) : ℝ) ≤ N := by exact_mod_cast p.1.isLt.le
    have hj : ((p.2.1 : ℕ) : ℝ) ≤ N := by exact_mod_cast p.2.1.isLt.le
    have hk : ((p.2.2 : ℕ) : ℝ) ≤ N := by exact_mod_cast p.2.2.isLt.le
    calc
      _ ≤ |((p.1 : ℕ) : ℝ) * x t| + |((p.2.1 : ℕ) : ℝ) * y t| +
          |((p.2.2 : ℕ) : ℝ) * z t| := by
        change |((p.1 : ℕ) : ℝ) * x t + ((p.2.1 : ℕ) : ℝ) * y t +
          ((p.2.2 : ℕ) : ℝ) * z t| ≤ _
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (N : ℝ) * |x t| + (N : ℝ) * |y t| + (N : ℝ) * |z t| := by
        simp only [abs_mul, Nat.abs_cast]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hi (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hj (abs_nonneg _)))
          (mul_le_mul_of_nonneg_right hk (abs_nonneg _))
      _ = (N : ℝ) * (|x t| + |y t| + |z t|) := by ring
      _ ≤ (N : ℝ) * K := mul_le_mul_of_nonneg_left (hs t) (Nat.cast_nonneg _)
  let shifted (p : Fin N × Fin N × Fin N) (t : Fin 2) : ℝ :=
    linear x y z (toExponents p) t + (N : ℝ) * K
  have hshifted (p : Fin N × Fin N × Fin N) (t : Fin 2) :
      0 ≤ shifted p t ∧ shifted p t < ((L * N : ℕ) : ℝ) := by
    have h := abs_le.mp (hbounded p t)
    have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
    change 0 ≤ linear x y z (toExponents p) t + (N : ℝ) * K ∧ _
    constructor
    · linarith only [h.1]
    · change linear x y z (toExponents p) t + (N : ℝ) * K < ((L * N : ℕ) : ℝ)
      simp only [L, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      linarith only [h.2, hNreal]
  let bin (p : Fin N × Fin N × Fin N) (t : Fin 2) : Fin (L * N) :=
    ⟨Nat.floor (shifted p t), (Nat.floor_lt (hshifted p t).1).2 (hshifted p t).2⟩
  let box (p : Fin N × Fin N × Fin N) : Fin (L * N) × Fin (L * N) :=
    (bin p 0, bin p 1)
  have hcard : Fintype.card (Fin (L * N) × Fin (L * N)) <
      Fintype.card (Fin N × Fin N × Fin N) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    have hLN : L * L < N := Nat.lt_succ_self _
    calc
      (L * N) * (L * N) = (L * L) * (N * N) := by ring
      _ < N * (N * N) := Nat.mul_lt_mul_of_pos_right hLN (Nat.mul_pos hN hN)
  obtain ⟨p, q, hpq, hbox⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard
  refine ⟨toExponents p, toExponents q, ?_, ?_⟩
  · intro heq
    apply hpq
    exact Prod.ext (Fin.ext (congrArg Prod.fst heq))
      (Prod.ext (Fin.ext (congrArg (fun a : Exponents => a.2.1) heq))
        (Fin.ext (congrArg (fun a : Exponents => a.2.2) heq)))
  · intro t
    have heq : Nat.floor (shifted p t) = Nat.floor (shifted q t) := by
      fin_cases t
      · exact congrArg (fun a : Fin (L * N) × Fin (L * N) => a.1.val) hbox
      · exact congrArg (fun a : Fin (L * N) × Fin (L * N) => a.2.val) hbox
    have hp₁ := Nat.floor_le (hshifted p t).1
    have hp₂ := Nat.lt_floor_add_one (shifted p t)
    have hq₁ := Nat.floor_le (hshifted q t).1
    have hq₂ := Nat.lt_floor_add_one (shifted q t)
    rw [heq] at hp₁ hp₂
    dsimp only [shifted] at hp₁ hp₂ hq₁ hq₂
    exact abs_lt.mpr ⟨by linarith only [hp₁, hq₂], by linarith only [hq₁, hp₂]⟩

private theorem abs_sub_lt_of_log_sub_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : Real.log a - Real.log b < Real.log 2) : |a - b| < b := by
  have hlog : Real.log a < Real.log (2 * b) := by
    rw [Real.log_mul (by norm_num) hb.ne']
    linarith only [h]
  have hlt : a < 2 * b := (Real.log_lt_log_iff ha (by positivity)).1 hlog
  exact abs_lt.mpr ⟨by linarith only [ha], by linarith only [hlt]⟩

private theorem packPositive (x y z : Fin 3 → ℝ)
    (hx : x 0 * x 1 * x 2 = 1) (hy : y 0 * y 1 * y 2 = 1) (hz : z 0 * z 1 * z 2 = 1)
    (hxp : ∀ t, 0 < x t) (hyp : ∀ t, 0 < y t) (hzp : ∀ t, 0 < z t) :
    ∃ i j k l m n : ℕ, (i ≠ l ∨ j ≠ m ∨ k ≠ n) ∧
      let D := fun t : Fin 3 => x t ^ i * y t ^ j * z t ^ k - x t ^ l * y t ^ m * z t ^ n
      |D 0 * D 1 * D 2| < 1 := by
  let width : ℝ := Real.log 2 / 3
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hwidth : 0 < width := div_pos hlog2 (by norm_num)
  let X (t : Fin 3) := Real.log (x t) / width
  let Y (t : Fin 3) := Real.log (y t) / width
  let Z (t : Fin 3) := Real.log (z t) / width
  let mon (p : Exponents) (t : Fin 3) := x t ^ p.1 * y t ^ p.2.1 * z t ^ p.2.2
  have hpos (p : Exponents) (t : Fin 3) : 0 < mon p t := by
    dsimp only [mon]
    have := hxp t
    have := hyp t
    have := hzp t
    positivity
  have hprod (p : Exponents) : mon p 0 * mon p 1 * mon p 2 = 1 := by
    have hx' : (x 0 ^ p.1 * x 1 ^ p.1 * x 2 ^ p.1) = 1 := by
      simpa only [mul_pow, one_pow] using congrArg (fun a : ℝ => a ^ p.1) hx
    have hy' : (y 0 ^ p.2.1 * y 1 ^ p.2.1 * y 2 ^ p.2.1) = 1 := by
      simpa only [mul_pow, one_pow] using congrArg (fun a : ℝ => a ^ p.2.1) hy
    have hz' : (z 0 ^ p.2.2 * z 1 ^ p.2.2 * z 2 ^ p.2.2) = 1 := by
      simpa only [mul_pow, one_pow] using congrArg (fun a : ℝ => a ^ p.2.2) hz
    dsimp only [mon]
    calc
      _ = (x 0 ^ p.1 * x 1 ^ p.1 * x 2 ^ p.1) *
          (y 0 ^ p.2.1 * y 1 ^ p.2.1 * y 2 ^ p.2.1) *
          (z 0 ^ p.2.2 * z 1 ^ p.2.2 * z 2 ^ p.2.2) := by ring
      _ = 1 := by simp only [hx', hy', hz', mul_one]
  have hlogs (p : Exponents) : Real.log (mon p 0) + Real.log (mon p 1) + Real.log (mon p 2) = 0 := by
    have h := congrArg Real.log (hprod p)
    rw [Real.log_mul (mul_ne_zero (hpos p 0).ne' (hpos p 1).ne') (hpos p 2).ne',
      Real.log_mul (hpos p 0).ne' (hpos p 1).ne', Real.log_one] at h
    exact h
  have hlog (p : Exponents) (t : Fin 3) : Real.log (mon p t) = width * linear X Y Z p t := by
    dsimp only [mon, linear, X, Y, Z]
    rw [Real.log_mul (mul_ne_zero (pow_ne_zero _ (hxp t).ne') (pow_ne_zero _ (hyp t).ne'))
      (pow_ne_zero _ (hzp t).ne'),
      Real.log_mul (pow_ne_zero _ (hxp t).ne') (pow_ne_zero _ (hyp t).ne')]
    simp only [Real.log_pow]
    field_simp [hwidth.ne']
  obtain ⟨p, q, hpq, hbox⟩ := packLinear (fun t => X (Fin.castSucc t))
    (fun t => Y (Fin.castSucc t)) (fun t => Z (Fin.castSucc t))
  have hclose (t : Fin 2) : |Real.log (mon p (Fin.castSucc t)) -
      Real.log (mon q (Fin.castSucc t))| < width := by
    have h : |linear X Y Z p (Fin.castSucc t) - linear X Y Z q (Fin.castSucc t)| < 1 := hbox t
    rw [hlog, hlog, ← mul_sub, abs_mul, abs_of_pos hwidth]
    simpa only [mul_one] using (mul_lt_mul_of_pos_left h hwidth)
  have h₀ : |Real.log (mon p 0) - Real.log (mon q 0)| < width := hclose 0
  have h₁ : |Real.log (mon p 1) - Real.log (mon q 1)| < width := hclose 1
  have hd₀ := abs_lt.mp h₀
  have hd₁ := abs_lt.mp h₁
  -- The log in the third coordinate is minus the sum of the first two.
  have hdiff (t : Fin 3) : Real.log (mon p t) - Real.log (mon q t) < Real.log 2 := by
    fin_cases t
    · change Real.log (mon p 0) - Real.log (mon q 0) < Real.log 2
      linarith only [hd₀.2, show width = Real.log 2 / 3 from rfl, hlog2]
    · change Real.log (mon p 1) - Real.log (mon q 1) < Real.log 2
      linarith only [hd₁.2, show width = Real.log 2 / 3 from rfl, hlog2]
    · change Real.log (mon p 2) - Real.log (mon q 2) < Real.log 2
      linarith only [hd₀.1, hd₁.1, hlogs p, hlogs q, show width = Real.log 2 / 3 from rfl, hlog2]
  have hd (t : Fin 3) : |mon p t - mon q t| < mon q t :=
    abs_sub_lt_of_log_sub_lt (hpos p t) (hpos q t) (hdiff t)
  refine ⟨p.1, p.2.1, p.2.2, q.1, q.2.1, q.2.2, ?_, ?_⟩
  · by_contra! heq
    exact hpq (Prod.ext heq.1 (Prod.ext heq.2.1 heq.2.2))
  · change |(mon p 0 - mon q 0) * (mon p 1 - mon q 1) * (mon p 2 - mon q 2)| < 1
    rw [abs_mul, abs_mul]
    calc
      _ ≤ mon q 0 * mon q 1 * |mon p 2 - mon q 2| := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hd 0).le (hd 1).le (abs_nonneg _) (hpos q 0).le) (abs_nonneg _)
      _ < mon q 0 * mon q 1 * mon q 2 :=
        mul_lt_mul_of_pos_left (hd 2) (mul_pos (hpos q 0) (hpos q 1))
      _ = 1 := hprod q

private theorem coord_ne_zero (a : Fin 3 → ℝ) (ha : a 0 * a 1 * a 2 = 1) (t : Fin 3) :
    a t ≠ 0 := by
  intro ht
  fin_cases t
  · change a 0 = 0 at ht
    norm_num [ht] at ha
  · change a 1 = 0 at ht
    norm_num [ht] at ha
  · change a 2 = 0 at ht
    norm_num [ht] at ha

/-- Two distinct exponent triples have coordinate differences whose product has size below one. -/
theorem pack (x y z : Fin 3 → ℝ) (hx : x 0 * x 1 * x 2 = 1)
    (hy : y 0 * y 1 * y 2 = 1) (hz : z 0 * z 1 * z 2 = 1) :
    ∃ i j k l m n : ℕ, (i ≠ l ∨ j ≠ m ∨ k ≠ n) ∧
      let D := fun t : Fin 3 => x t ^ i * y t ^ j * z t ^ k - x t ^ l * y t ^ m * z t ^ n
      |D 0 * D 1 * D 2| < 1 := by
  -- Even exponents reduce the general case to positive coordinates.
  obtain ⟨i, j, k, l, m, n, hne, hsmall⟩ := packPositive (fun t => x t ^ 2)
    (fun t => y t ^ 2) (fun t => z t ^ 2)
    (by simp only [← mul_pow, hx, one_pow])
    (by simp only [← mul_pow, hy, one_pow])
    (by simp only [← mul_pow, hz, one_pow])
    (fun t => sq_pos_of_ne_zero (coord_ne_zero x hx t))
    (fun t => sq_pos_of_ne_zero (coord_ne_zero y hy t))
    (fun t => sq_pos_of_ne_zero (coord_ne_zero z hz t))
  refine ⟨2 * i, 2 * j, 2 * k, 2 * l, 2 * m, 2 * n, ?_, ?_⟩
  · by_contra! heq
    rcases heq with ⟨hi, hj, hk⟩
    rcases hne with h | h | h <;> omega
  · simpa only [pow_mul] using hsmall

end OMA.UnitPacking

namespace OMA.UnitPacking.Cb

/-- Scalar height comparison. The difference belongs to the integral order.
The product over the three real places is its integral norm. This realizes
the rank-one, integral case of simultaneous adelic comparison directly. -/
lemma compare_units (x y z : Cb) (hx : x.N = 1) (hy : y.N = 1) (hz : z.N = 1) :
    ∃ i j k l m n : ℕ, (i ≠ l ∨ j ≠ m ∨ k ≠ n) ∧
      x^i*y^j*z^k=x^l*y^m*z^n := by
  obtain ⟨r,hr,hN⟩ := places
  obtain ⟨i,j,k,l,m,n,hne,hD⟩ := pack
    (fun t => ev (r t) x) (fun t => ev (r t) y) (fun t => ev (r t) z)
    (by rw [hN,hx,Int.cast_one])
    (by rw [hN,hy,Int.cast_one])
    (by rw [hN,hz,Int.cast_one])
  refine ⟨i,j,k,l,m,n,hne,n_zero ?_⟩
  let d := dif (x^i*y^j*z^k) (x^l*y^m*z^n)
  have hn : |(d.N:ℝ)| < 1 := by
    rw [← hN]
    simp only [d, ev_dif, ev_mul (hr _), ev_pow (hr _)]
    exact hD
  have hi : |d.N| < (1:ℤ) := by exact_mod_cast hn
  rw [abs_lt] at hi
  change d.N=0
  omega

theorem thue (h v : ℤ) : -101*h^3+33*h^2*v+378*h*v^2+74*v^3 ≠ 1 := by
  intro he
  obtain ⟨i,j,k,l,m,n,hne,hp⟩ := compare_units E F (G h v) e_norm f_norm (g_norm h v he)
  obtain ⟨rfl,rfl,rfl⟩ := injective_triple he i j k l m n hp
  simp at hne

end OMA.UnitPacking.Cb

namespace OMA.SmallOddOrders

set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma exception_of_gate {d c e n : ℕ} {b : ℤ}
    (he : e=9 ∨ e=15 ∨ e=25) (ho : 2*e ∣ n)
    (hg : gate d c b.natAbs n = true) :
    ((d=313 ∨ d=559 ∨ d=571) ∧ e=9) ∨ witness d c b e ∨ tiny d c b e ∨
      (d=443 ∧ e=9 ∧ c=5 ∧ b.natAbs=2) := by
  unfold gate at hg
  obtain ⟨h₉,h₁₅,h₂₅⟩ := of_decide_eq_true hg
  rcases he with rfl|rfl|rfl
  · rcases h₉ ho with h|h|h|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
    · exact .inl ⟨.inl h,rfl⟩
    · exact .inl ⟨.inr (.inl h),rfl⟩
    · exact .inl ⟨.inr (.inr h),rfl⟩
    · rcases h with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
      · exact .inr (.inr (.inr ⟨rfl,rfl,rfl,h⟩))
      · rcases (show b=4 ∨ b= -4 by omega) with rfl|rfl
        · exact .inr (.inl ex_443_11_pos)
        · exact .inr (.inl ex_443_11_neg)
      · rcases (show b=8 ∨ b= -8 by omega) with rfl|rfl
        · exact .inr (.inl ex_443_19_pos)
        · exact .inr (.inl ex_443_19_neg)
    · rcases h with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
      · rcases (show b=1 ∨ b= -1 by omega) with rfl|rfl
        · exact .inr (.inr (.inl ex_457_5_pos))
        · exact .inr (.inr (.inl ex_457_5_neg))
      · rcases (show b=2 ∨ b= -2 by omega) with rfl|rfl
        · exact .inr (.inl ex_457_6_pos)
        · exact .inr (.inl ex_457_6_neg)
      · rcases (show b=4 ∨ b= -4 by omega) with rfl|rfl
        · exact .inr (.inr (.inl ex_457_10_pos))
        · exact .inr (.inr (.inl ex_457_10_neg))
      · rcases (show b=3 ∨ b= -3 by omega) with rfl|rfl
        · exact .inr (.inr (.inl ex_457_13_pos))
        · exact .inr (.inr (.inl ex_457_13_neg))
      · rcases (show b=4 ∨ b= -4 by omega) with rfl|rfl
        · exact .inr (.inr (.inl ex_457_15_pos))
        · exact .inr (.inr (.inl ex_457_15_neg))
      · rcases (show b=2 ∨ b= -2 by omega) with rfl|rfl
        · exact .inr (.inl ex_457_18_pos)
        · exact .inr (.inl ex_457_18_neg)
      · rcases (show b=6 ∨ b= -6 by omega) with rfl|rfl
        · exact .inr (.inl ex_457_25_pos)
        · exact .inr (.inl ex_457_25_neg)
      · rcases (show b=10 ∨ b= -10 by omega) with rfl|rfl
        · exact .inr (.inr (.inl ex_457_26_pos))
        · exact .inr (.inr (.inl ex_457_26_neg))
      · rcases (show b=4 ∨ b= -4 by omega) with rfl|rfl
        · exact .inr (.inr (.inl ex_457_30_pos))
        · exact .inr (.inr (.inl ex_457_30_neg))
    · rcases h with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
      · rcases (show b=3 ∨ b= -3 by omega) with rfl|rfl
        · exact .inr (.inl ex_461_7_pos)
        · exact .inr (.inl ex_461_7_neg)
      · rcases (show b=1 ∨ b= -1 by omega) with rfl|rfl
        · exact .inr (.inl ex_461_13_pos)
        · exact .inr (.inl ex_461_13_neg)
      · rcases (show b=15 ∨ b= -15 by omega) with rfl|rfl
        · exact .inr (.inl ex_461_31_pos)
        · exact .inr (.inl ex_461_31_neg)
    · rcases h with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
      · rcases (show b=2 ∨ b= -2 by omega) with rfl|rfl
        · exact .inr (.inl ex_509_7_pos)
        · exact .inr (.inl ex_509_7_neg)
      · rcases (show b=3 ∨ b= -3 by omega) with rfl|rfl
        · exact .inr (.inl ex_509_13_pos)
        · exact .inr (.inl ex_509_13_neg)
      · rcases (show b=4 ∨ b= -4 by omega) with rfl|rfl
        · exact .inr (.inl ex_509_22_pos)
        · exact .inr (.inl ex_509_22_neg)
    · rcases h with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
      · rcases (show b=1 ∨ b= -1 by omega) with rfl|rfl
        · exact .inr (.inr (.inl ex_535_3_pos))
        · exact .inr (.inr (.inl ex_535_3_neg))
      · rcases (show b=2 ∨ b= -2 by omega) with rfl|rfl
        · exact .inr (.inr (.inl ex_535_6_pos))
        · exact .inr (.inr (.inl ex_535_6_neg))
      · rcases (show b=1 ∨ b= -1 by omega) with rfl|rfl
        · exact .inr (.inl ex_535_7_pos)
        · exact .inr (.inl ex_535_7_neg)
      · rcases (show b=3 ∨ b= -3 by omega) with rfl|rfl
        · exact .inr (.inr (.inl ex_535_13_pos))
        · exact .inr (.inr (.inl ex_535_13_neg))
      · rcases (show b=5 ∨ b= -5 by omega) with rfl|rfl
        · exact .inr (.inl ex_535_15_pos)
        · exact .inr (.inl ex_535_15_neg)
      · rcases (show b=8 ∨ b= -8 by omega) with rfl|rfl
        · exact .inr (.inl ex_535_18_pos)
        · exact .inr (.inl ex_535_18_neg)
      · rcases (show b=1 ∨ b= -1 by omega) with rfl|rfl
        · exact .inr (.inr (.inl ex_535_21_pos))
        · exact .inr (.inr (.inl ex_535_21_neg))
      · rcases (show b=10 ∨ b= -10 by omega) with rfl|rfl
        · exact .inr (.inr (.inl ex_535_26_pos))
        · exact .inr (.inr (.inl ex_535_26_neg))
      · rcases (show b=15 ∨ b= -15 by omega) with rfl|rfl
        · exact .inr (.inr (.inl ex_535_35_pos))
        · exact .inr (.inr (.inl ex_535_35_neg))
    · rcases h with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
      · rcases (show b=1 ∨ b= -1 by omega) with rfl|rfl
        · exact .inr (.inr (.inl ex_583_3_pos))
        · exact .inr (.inr (.inl ex_583_3_neg))
      · rcases (show b=2 ∨ b= -2 by omega) with rfl|rfl
        · exact .inr (.inr (.inl ex_583_5_pos))
        · exact .inr (.inr (.inl ex_583_5_neg))
      · rcases (show b=2 ∨ b= -2 by omega) with rfl|rfl
        · exact .inr (.inr (.inl ex_583_6_pos))
        · exact .inr (.inr (.inl ex_583_6_neg))
      · rcases (show b=2 ∨ b= -2 by omega) with rfl|rfl
        · exact .inr (.inr (.inl ex_583_10_pos))
        · exact .inr (.inr (.inl ex_583_10_neg))
      · rcases (show b=2 ∨ b= -2 by omega) with rfl|rfl
        · exact .inr (.inr (.inl ex_583_13_pos))
        · exact .inr (.inr (.inl ex_583_13_neg))
      · rcases (show b=2 ∨ b= -2 by omega) with rfl|rfl
        · exact .inr (.inl ex_583_18_pos)
        · exact .inr (.inl ex_583_18_neg)
      · rcases (show b=2 ∨ b= -2 by omega) with rfl|rfl
        · exact .inr (.inr (.inl ex_583_26_pos))
        · exact .inr (.inr (.inl ex_583_26_neg))
      · rcases (show b=8 ∨ b= -8 by omega) with rfl|rfl
        · exact .inr (.inl ex_583_30_pos)
        · exact .inr (.inl ex_583_30_neg)
      · rcases (show b=11 ∨ b= -11 by omega) with rfl|rfl
        · exact .inr (.inl ex_583_33_pos)
        · exact .inr (.inl ex_583_33_neg)
  · obtain ⟨rfl,h⟩ := h₁₅ ho
    rcases h with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
    · rcases (show b=1 ∨ b= -1 by omega) with rfl|rfl
      · exact .inr (.inl ex_587_5_pos)
      · exact .inr (.inl ex_587_5_neg)
    · rcases (show b=5 ∨ b= -5 by omega) with rfl|rfl
      · exact .inr (.inl ex_587_11_pos)
      · exact .inr (.inl ex_587_11_neg)
    · rcases (show b=4 ∨ b= -4 by omega) with rfl|rfl
      · exact .inr (.inl ex_587_34_pos)
      · exact .inr (.inl ex_587_34_neg)
    · rcases (show b=11 ∨ b= -11 by omega) with rfl|rfl
      · exact .inr (.inl ex_587_35_pos)
      · exact .inr (.inl ex_587_35_neg)
  · exact (h₂₅ ho).elim

set_option maxRecDepth 4096 in
lemma reject313 (a u : ℕ) (h : 313*u^2+2=a^9) : False := by
  have hh : (a:ZMod 313)^9 = 2 := by
    have hv := congrArg (fun x : ℕ => (x:ZMod 313)) h.symm
    have hz : (313 : ZMod 313) = 0 := by decide +kernel
    simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,hz,zero_mul,
      zero_add] using hv
  have ht : ∀ x : ZMod 313, x^9 ≠ 2 := by decide +kernel
  exact ht a hh

set_option maxRecDepth 4096 in
lemma reject559 (a u : ℕ) (h : 559*u^2+2=a^9) : False := by
  have hh : (a:ZMod 13)^9 = 2 := by
    have hv := congrArg (fun x : ℕ => (x:ZMod 13)) h.symm
    have hz : (559 : ZMod 13) = 0 := by decide +kernel
    simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,hz,zero_mul,
      zero_add] using hv
  have ht : ∀ x : ZMod 13, x^9 ≠ 2 := by decide +kernel
  exact ht a hh

set_option maxRecDepth 4096 in
lemma reject571 (a u : ℕ) (h : 571*u^2+2=a^9) : False := by
  have hh : (a:ZMod 571)^9 = 2 := by
    have hv := congrArg (fun x : ℕ => (x:ZMod 571)) h.symm
    have hz : (571 : ZMod 571) = 0 := by decide +kernel
    simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,hz,zero_mul,
      zero_add] using hv
  have ht : ∀ x : ZMod 571, x^9 ≠ 2 := by decide +kernel
  exact ht a hh

/-- Exclusion for a single base. The other point and both
primitivity assumptions in the original target are unnecessary. -/
theorem odd_small {d e a u : ℕ} (hlo : 300 < d) (hd : d ≤ 600) (hsf : Squarefree d)
    (he : e=9 ∨ e=15 ∨ e=25) (ha : 2 < a) (hdo : d%2=1)
    (hA : a%8=(d+2)%8) (hs : d*u^2+2=a^e) : False := by
  have hpos : 0 < d := by omega
  have : IsDomain (Quad d) := neg_domain (by omega)
  have hao : Odd a := Nat.odd_iff.mpr (by omega)
  obtain ⟨h1,g,hg,hk⟩ := full_order hpos ha hao he hs
  obtain ⟨hI,hn⟩ := initial_rep hao (by omega : 0 < e) hs
  obtain ⟨c,r,hc,hu,hr,hk',hm,hJ⟩ := reduce_small hpos hd hao.pos hI hn
  obtain ⟨n,x,y,hN,hc',ht⟩ := read_table (all_small hlo hd hdo hsf) hc hu hr hk' hm
  have hdiv : 2*e ∣ n := by
    rw [← hg]
    exact (hk n).mpr (verify_power hc hJ hN hc')
  let α : Quad d := ⟨2,u⟩
  let I : Ideal (Quad d) := Ideal.span {(a:Quad d),α}
  let P : Ideal (Quad d) := Ideal.span {2,α}
  have hco : IsCoprime (a:Quad d) 2 := by
    have hh := (hao.coprime_two_right.isCoprime).map (Int.castRingHom (Quad d))
    simpa using hh
  have hα : α.norm = 2*(a:ℤ)^e := by
    have h : (d:ℤ)*u^2+2=(a:ℤ)^e := by exact_mod_cast hs
    dsimp only [α,Zsqrtd.norm_def]
    linarith only [h]
  have htr : α + star α = 4 := by ext <;> norm_num [α]
  have hnorm : α * star α = 2*(a:Quad d)^e := by
    rw [← Zsqrtd.norm_eq_mul_conj,hα]
    push_cast
    rfl
  have hP : P^2 = Ideal.span {2} := above_two hco.pow_left htr hnorm
  have hpi : P*I^e = Ideal.span {α} := by
    unfold I
    rw [odd_part hco htr hnorm e (by omega) le_rfl]
    exact strand hco.pow_left hnorm
  rcases exception_of_gate he hdiv ht with ⟨hD,rfl⟩|hw|hw|⟨rfl,rfl,rfl,hr'⟩
  · rcases hD with rfl|rfl|rfl
    · exact reject313 a u hs
    · exact reject559 a u hs
    · exact reject571 a u hs
  · exact no_witness hpos (Nat.odd_iff.mpr (by omega : e%2=1)) hJ (u:=u) hP hpi hw
  · exact no_tiny hpos hJ (u:=u) hP hpi hw
  · exact reject443 (u:=u) hr' hJ hP hpi OMA.UnitPacking.Cb.thue

end OMA.SmallOddOrders

theorem OMA.solution : OMA.R_arxiv_1801_04770_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro d e a b u v hlo hd hsf he ha _ ho hA _ _ _ hs _
  exact (OMA.SmallOddOrders.odd_small hlo hd hsf he ha ho hA hs).elim
