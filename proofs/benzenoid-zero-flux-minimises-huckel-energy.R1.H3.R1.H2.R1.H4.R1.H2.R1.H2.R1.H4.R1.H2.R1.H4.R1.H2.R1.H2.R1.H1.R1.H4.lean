import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
import Mathlib
/-! Compact direct reciprocal high-degree coefficient proof. Credit: @mrjohnson27 for the public prospective reciprocal coefficient split and @damred for independent direct principal-minor transport. -/
section

namespace Astra2.BenzenoidTwoAdjacent

noncomputable def phase (u : ℝ) : ℂ := Complex.exp ((u : ℂ)*Complex.I)
lemma phase_add (u v : ℝ) : phase (u+v)=phase u*phase v := by
  unfold phase
  rw [Complex.ofReal_add,add_mul,Complex.exp_add]
lemma phase_zero : phase 0=1 := by simp [phase]
lemma phase_unit (u : ℝ) : phase u*phase (-u)=1 := by
  rw [← phase_add,add_neg_cancel,phase_zero]
lemma phase_re (u : ℝ) : (phase u).re=Real.cos u := by simp [phase,Complex.exp_re,Complex.mul_re,Complex.mul_im]
end Astra2.BenzenoidTwoAdjacent
end

section

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent

/-- Exact normalized variables: X,a0,b0,a1,b1,a2,b2,s0,s1,s2,m0,m1,m2,p0,p1,p2.
p_i are nonnegative PSD gaps. Algebraic relation to a_i b_i-s_i² is
not required for this angular certificate; it is used separately. -/
structure StarScalarData where
  v : Fin 16 → ℝ
  nonneg : ∀ i, 0≤ v i
  hs0 : v 7 ≤ 1/2
  hs1 : v 8 ≤ 1/2
  hs2 : v 9 ≤ 1/2
  hm0 : v 10 ≤ 1
  hm1 : v 11 ≤ 1
  hm2 : v 12 ≤ 1
end Astra2.BenzenoidFourAdjacent
end

section

namespace Astra2.BenzenoidFourAdjacent
open Matrix
open scoped BigOperators

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Add one constant scalar to every entry of precisely the selected rows. -/
def starAddRows (A : Matrix ι ι R) (s : Finset ι) (c : R) : Matrix ι ι R :=
  fun i j => A i j + if i ∈ s then c else 0

lemma starAddRows_nil (A : Matrix ι ι R) (c : R) : starAddRows A ∅ c = A := by
  ext i j
  simp [starAddRows]

lemma starAddRows_insert (A : Matrix ι ι R) (s : Finset ι) (j : ι) (c : R) (hj : j ∉ s) :
    starAddRows A (insert j s) c =
      (starAddRows A s c).updateRow j ((starAddRows A s c) j + c • (fun _ => 1)) := by
  ext i k
  by_cases h : i=j
  · subst i
    simp [starAddRows,hj,Matrix.updateRow,Function.update,smul_eq_mul]
  · simp [starAddRows,h,Matrix.updateRow,Function.update,smul_eq_mul]

lemma starAddRows_constant_unchanged (A : Matrix ι ι R) (s : Finset ι) (i : ι) (c : R)
    (hi : i ∉ s) (hA : A i = fun _ => 1) : (starAddRows A s c).det = A.det := by
  induction s using Finset.induction_on with
  | empty => rw [starAddRows_nil]
  | insert j s hj ih =>
    have his : i ∉ s := fun hs => hi (Finset.mem_insert_of_mem hs)
    have hji : j ≠ i := by
      intro e
      apply hi
      rw [←e]
      exact Finset.mem_insert_self j s
    have Hrow : (starAddRows A s c) i = fun _ => 1 := by
      funext k
      simp [starAddRows,his,congrFun hA k]
    rw [starAddRows_insert A s j c hj,←Hrow,
      Matrix.det_updateRow_add_smul_self _ hji c,ih his]

lemma starAddRows_replace_comm (A : Matrix ι ι R) (s : Finset ι) (j : ι) (c : R) (hj : j ∉ s) :
    (starAddRows A s c).updateRow j (fun _ => 1) =
      starAddRows (A.updateRow j (fun _ => 1)) s c := by
  ext i k
  by_cases h : i=j
  · subst i
    simp [starAddRows,hj,Matrix.updateRow,Function.update]
  · simp [starAddRows,h,Matrix.updateRow,Function.update]

/-- Universal rank-one determinant identity without any invertibility
hypothesis, obtained by genuine determinant multilinearity. -/
theorem starAddRows_det (A : Matrix ι ι R) (s : Finset ι) (c : R) :
    (starAddRows A s c).det =
      A.det+c*∑ i ∈ s, (A.updateRow i (fun _ => 1)).det := by
  induction s using Finset.induction_on with
  | empty => simp [starAddRows_nil]
  | insert j s hj ih =>
    rw [starAddRows_insert A s j c hj,Matrix.det_updateRow_add,Matrix.updateRow_eq_self,
      Matrix.det_updateRow_smul,starAddRows_replace_comm A s j c hj]
    have H := starAddRows_constant_unchanged (A.updateRow j (fun _ => 1)) s j c hj (by simp)
    rw [H,ih,Finset.sum_insert hj]
    ring

def starConstMatrix (c : R) : Matrix ι ι R := fun _ _ => c

/-- All-row rank-one update, valid also for the singular sparse base. -/
theorem starRankOne_det (A : Matrix ι ι R) (c : R) :
    (A + starConstMatrix c).det =
      A.det+c*∑ i, (A.updateRow i (fun _ => 1)).det := by
  have E : A + starConstMatrix c = starAddRows A Finset.univ c := by
    ext i j
    simp [starAddRows,starConstMatrix,Matrix.add_apply]
  rw [E,starAddRows_det]

end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidFourAdjacent
open Matrix
open scoped Matrix BigOperators
open Astra2.BenzenoidTwoAdjacent

/-- Literal cyclic physical six-port matrix, independent of all
private scalar structures. This is a useful exact statement boundary
for a future proof whose total source cannot fit one registration. -/
noncomputable def starLiteralMatrix (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
  let X : ℂ := v 0
  let d : Fin 6 → ℂ := ![v 1+v 12,v 2+v 10,v 3+v 10,v 4+v 11,v 5+v 11,v 6+v 12]
  let b : Fin 6 → ℂ := ![v 7,v 10,v 8,v 11,v 9,v 12]
  let e (φ : Fin 6 → ℝ) (i : Fin 6) :=
    X*(if i.val%2=0 then 1-b i*Complex.exp ((φ i:ℂ)*Complex.I)
       else b i*Complex.exp ((φ i:ℂ)*Complex.I))
  fun i j=>(if i=j then 1+X*(1+d i) else if j=i+1 then e θ i
    else if i=j+1 then e (-θ) j else 0)-X^2/(1+3*X)
end Astra2.BenzenoidFourAdjacent
end

section

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix Polynomial
open scoped Matrix BigOperators
/-- The actual sparse six-port matrix, with the nonnegative central
radial parameter replaced by a formal polynomial variable. Every other
physical datum and every original phase stays fixed. -/
noncomputable def starDegreeBase (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) :
    Matrix (Fin 6) (Fin 6) (Polynomial ℂ) :=
  let X : Polynomial ℂ := Polynomial.X
  let d : Fin 6 → ℂ := ![v 1+v 12,v 2+v 10,v 3+v 10,v 4+v 11,v 5+v 11,v 6+v 12]
  let b : Fin 6 → ℂ := ![v 7,v 10,v 8,v 11,v 9,v 12]
  let e (φ : Fin 6 → ℝ) (i : Fin 6) :=
    X * Polynomial.C (if i.val%2=0 then 1-b i*Complex.exp ((φ i:ℂ)*Complex.I)
       else b i*Complex.exp ((φ i:ℂ)*Complex.I))
  fun i j=>if i=j then 1+X*Polynomial.C (1+d i) else if j=i+1 then e θ i
    else if i=j+1 then e (-θ) j else 0

/-- The exact denominator-cleared radial gap polynomial; the row-replacement
sum is the genuine rank-one determinant contribution. -/
noncomputable def starDegreeGap (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) : Polynomial ℂ :=
  let X : Polynomial ℂ := Polynomial.X
  let A (φ : Fin 6 → ℝ) := starDegreeBase v φ
  (1+3*X)*((A 0).det-(A θ).det) -
    X^2*(∑ i, ((A 0).updateRow i (fun _=>1)).det -
      ∑ i, ((A θ).updateRow i (fun _=>1)).det)
end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidFourAdjacent
open Polynomial
open scoped BigOperators

/-- Set only the central nonnegative radial variable of the original
star data; all incidence/middle coefficients and PSD quantities stay. -/
noncomputable def starRadialAt (d : StarScalarData) (x : ℝ) (hx : 0≤ x) : StarScalarData :=
  { v := Function.update d.v 0 x
    nonneg := by
      intro i
      by_cases h : i=0
      · subst i; simpa using hx
      · simpa [Function.update_of_ne h] using d.nonneg i
    hs0 := by simpa [Function.update_of_ne (show (7:Fin 16)≠0 by decide)] using d.hs0
    hs1 := by simpa [Function.update_of_ne (show (8:Fin 16)≠0 by decide)] using d.hs1
    hs2 := by simpa [Function.update_of_ne (show (9:Fin 16)≠0 by decide)] using d.hs2
    hm0 := by simpa [Function.update_of_ne (show (10:Fin 16)≠0 by decide)] using d.hm0
    hm1 := by simpa [Function.update_of_ne (show (11:Fin 16)≠0 by decide)] using d.hm1
    hm2 := by simpa [Function.update_of_ne (show (12:Fin 16)≠0 by decide)] using d.hm2 }

lemma starRadialAt_zero (d : StarScalarData) (x : ℝ) (hx : 0≤ x) :
    (starRadialAt d x hx).v 0=x := by simp [starRadialAt]
lemma starRadialAt_other (d : StarScalarData) (x : ℝ) (hx : 0≤ x) (i : Fin 16) (hi : i≠0) :
    (starRadialAt d x hx).v i=d.v i := by simp [starRadialAt,Function.update_of_ne hi]
end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidFourAdjacent
open Polynomial
open scoped BigOperators

noncomputable def starRealPartPolynomial (p : Polynomial ℂ) : Polynomial ℝ :=
  p.sum fun n a => Polynomial.monomial n a.re

lemma starRealPartPolynomial_coeff (p : Polynomial ℂ) (n : ℕ) :
    (starRealPartPolynomial p).coeff n=(p.coeff n).re := by
  unfold starRealPartPolynomial
  rw [Polynomial.coeff_sum,Polynomial.sum,Finset.sum_eq_single n]
  · simp
  · intro a ha hne; simp [Polynomial.coeff_monomial,hne,Ne.symm hne]
  · intro hn; simp [Polynomial.notMem_support_iff.mp hn]

lemma starRealPartPolynomial_eval (p : Polynomial ℂ) (x : ℝ) :
    (starRealPartPolynomial p).eval x=(p.eval (x:ℂ)).re := by
  unfold starRealPartPolynomial Polynomial.sum
  change (Polynomial.evalRingHom x) (∑ n∈p.support, Polynomial.monomial n (p.coeff n).re) =
    (p.eval (x:ℂ)).re
  rw [map_sum,Polynomial.eval_eq_sum,Polynomial.sum,Complex.re_sum]
  simp only [Polynomial.coe_evalRingHom,Polynomial.eval_monomial]
  apply Finset.sum_congr rfl
  intro n hn
  rw [←Complex.ofReal_pow,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

lemma starDegreeGap_radialAt (d : StarScalarData) (θ : Fin 6 → ℝ) (x : ℝ) (hx : 0≤ x) :
    starDegreeGap (starRadialAt d x hx).v θ=starDegreeGap d.v θ := by
  have h (φ : Fin 6 → ℝ) : starDegreeBase (starRadialAt d x hx).v φ=starDegreeBase d.v φ := by
    ext i j
    unfold starDegreeBase
    simp only [starRadialAt_other d x hx 1 (by decide),starRadialAt_other d x hx 2 (by decide),starRadialAt_other d x hx 3 (by decide),starRadialAt_other d x hx 4 (by decide),starRadialAt_other d x hx 5 (by decide),starRadialAt_other d x hx 6 (by decide),starRadialAt_other d x hx 7 (by decide),starRadialAt_other d x hx 8 (by decide),starRadialAt_other d x hx 9 (by decide),starRadialAt_other d x hx 10 (by decide),starRadialAt_other d x hx 11 (by decide),starRadialAt_other d x hx 12 (by decide),starRadialAt_other d x hx 13 (by decide),starRadialAt_other d x hx 14 (by decide),starRadialAt_other d x hx 15 (by decide)] <;> rfl
  unfold starDegreeGap
  dsimp only
  rw [h 0,h θ]
end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidFourAdjacent
open Polynomial Matrix
open scoped Matrix BigOperators
/-- The precise reciprocal radial polynomial matrix appearing in the
public proposed reduction #406514, credited to @mrjohnson27. -/
noncomputable def starReciprocalMatrix (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) :
    Matrix (Fin 6) (Fin 6) (Polynomial ℂ) :=
  let X : Polynomial ℂ := Polynomial.X
  let d : Fin 6 → ℂ := ![v 1+v 12,v 2+v 10,v 3+v 10,v 4+v 11,v 5+v 11,v 6+v 12]
  let b : Fin 6 → ℂ := ![v 7,v 10,v 8,v 11,v 9,v 12]
  let e (φ : Fin 6 → ℝ) (i : Fin 6) := Polynomial.C
    (if i.val%2=0 then 1-b i*Complex.exp ((φ i:ℂ)*Complex.I)
      else b i*Complex.exp ((φ i:ℂ)*Complex.I))
  fun i j=>(X+3)*(if i=j then 1+X+Polynomial.C (d i)
    else if j=i+1 then e θ i else if i=j+1 then e (-θ) j else 0)-1

lemma starReciprocalMatrix_eval_scale (d : StarScalarData) (θ : Fin 6 → ℝ)
    (r : ℝ) (hr : 0<r) :
    (Polynomial.evalRingHom (r:ℂ)).mapMatrix (starReciprocalMatrix d.v θ) =
      ((r*(r+3):ℝ):ℂ) • starLiteralMatrix (starRadialAt d (1/r) (by positivity)).v θ := by
  have hrC : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
  have hr3R : r+3≠0 := by linarith
  have hr3 : (r:ℂ)+3≠0 := by exact_mod_cast hr3R
  have HD : (1+3*(1/(r:ℂ)))=((r:ℂ)+3)/(r:ℂ) := by
    field_simp [hrC] <;> ring
  ext i j
  change (starReciprocalMatrix d.v θ i j).eval (r:ℂ)=
    ((r*(r+3):ℝ):ℂ)*starLiteralMatrix (starRadialAt d (1/r) (by positivity)).v θ i j
  unfold starReciprocalMatrix starLiteralMatrix
  dsimp only
  simp only [starRadialAt_zero,starRadialAt_other d (1/r) (by positivity) 1 (by decide),
    starRadialAt_other d (1/r) (by positivity) 2 (by decide),
    starRadialAt_other d (1/r) (by positivity) 3 (by decide),
    starRadialAt_other d (1/r) (by positivity) 4 (by decide),
    starRadialAt_other d (1/r) (by positivity) 5 (by decide),
    starRadialAt_other d (1/r) (by positivity) 6 (by decide),
    starRadialAt_other d (1/r) (by positivity) 7 (by decide),
    starRadialAt_other d (1/r) (by positivity) 8 (by decide),
    starRadialAt_other d (1/r) (by positivity) 9 (by decide),
    starRadialAt_other d (1/r) (by positivity) 10 (by decide),
    starRadialAt_other d (1/r) (by positivity) 11 (by decide),
    starRadialAt_other d (1/r) (by positivity) 12 (by decide),
    Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_ofNat,Complex.ofReal_div,Complex.ofReal_one,
    sub_self,zero_add,HD]
  by_cases hij : i=j
  · simp only [if_pos hij,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_one,Polynomial.eval_ofNat]
    field_simp [hrC,hr3] <;> ring
  · by_cases hji : j=i+1
    · simp only [if_neg hij,if_pos hji,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_add,
        Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_one,Polynomial.eval_ofNat]
      field_simp [hrC,hr3] <;> ring
    · by_cases h : i=j+1
      · simp only [if_neg hij,if_neg hji,if_pos h,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_add,
          Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_one,Polynomial.eval_ofNat]
        field_simp [hrC,hr3] <;> ring
      · simp only [if_neg hij,if_neg hji,if_neg h,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_add,
          Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_one,Polynomial.eval_ofNat,Polynomial.eval_zero]
        field_simp [hrC,hr3] <;> ring
end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidFourAdjacent
open Polynomial
open scoped BigOperators

lemma starReflect_seven_eval (p : Polynomial ℝ) (hp : p.natDegree≤7)
    (r : ℝ) (hr : 0<r) :
    (p.reflect 7).eval r=r^7*p.eval (1/r) := by
  letI : Invertible r⁻¹ := invertibleOfNonzero (inv_ne_zero hr.ne')
  have E := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℝ) r⁻¹ 7 p hp
  rw [Polynomial.eval₂_id,Polynomial.eval₂_id,invOf_eq_inv,inv_inv,inv_pow,←div_eq_mul_inv] at E
  have H := (div_eq_iff (pow_ne_zero 7 hr.ne')).mp E
  simpa only [one_div,mul_comm] using H

lemma starPolynomialCoeff_mul_nonneg (p q : Polynomial ℝ)
    (hp : ∀ n,0≤ p.coeff n) (hq : ∀ n,0≤ q.coeff n) (n : ℕ) :
    0≤(p*q).coeff n := by
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun a _=>mul_nonneg (hp a.1) (hq a.2)

lemma starPolynomialCoeff_pow_nonneg (p : Polynomial ℝ)
    (hp : ∀ n,0≤ p.coeff n) (k n : ℕ) : 0≤(p^k).coeff n := by
  induction k generalizing n with
  | zero => simp only [pow_zero,Polynomial.coeff_one]; split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ]
    exact starPolynomialCoeff_mul_nonneg _ _ ih hp n

lemma starReciprocalScale_coeff_nonneg (n : ℕ) :
    0≤(((Polynomial.X:Polynomial ℝ)+3)^5).coeff n := by
  apply starPolynomialCoeff_pow_nonneg
  intro k
  rw [← Polynomial.C_ofNat 3,Polynomial.coeff_add,Polynomial.coeff_X,Polynomial.coeff_C]
  split_ifs <;> norm_num

/-- The actual real part of the reciprocal numerator determinant gap. -/
noncomputable def starReciprocalGap (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) : Polynomial ℝ :=
  starRealPartPolynomial ((starReciprocalMatrix v 0).det-(starReciprocalMatrix v θ).det)
end Astra2.BenzenoidFourAdjacent
end

section
/-!
The exact six-port normalized star determinant comparison is decomposed
into nonnegative coefficients of the denominator-cleared polynomial in
the true radial variable. The three angular debt degrees 5,6,7 are
separated, and degrees 0–4 form the remaining low sector.
Credit: @nlhoahiep (problem), the merged reduction authors, @damred.
-/
namespace Astra2.StarRadialDegreeReductionV5
open Matrix Polynomial
open scoped Matrix BigOperators

lemma radial_map_row (x : ℂ) (A : Matrix (Fin 6) (Fin 6) (Polynomial ℂ)) (i : Fin 6) :
    (Polynomial.evalRingHom x).mapMatrix (A.updateRow i (fun _=>1)) =
      ((Polynomial.evalRingHom x).mapMatrix A).updateRow i (fun _=>1) := by
  ext j k
  by_cases h : j=i
  · subst j; simp [RingHom.mapMatrix_apply,Matrix.updateRow,Function.update]
  · simp [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.updateRow,Function.update,h]
end Astra2.StarRadialDegreeReductionV5
end

section
namespace Astra2.BenzenoidFourAdjacent
open Polynomial Matrix
open scoped Matrix BigOperators
/-- Direct polynomial evaluation into the unchanged literal matrix.
Avoids the two six-by-six finite-case normalization expansions. -/
lemma starDegreeBase_eval_literal_add (v : Fin 16→ℝ) (φ : Fin 6→ℝ) :
    starLiteralMatrix v φ =
      (Polynomial.evalRingHom (v 0:ℂ)).mapMatrix (starDegreeBase v φ) +
        starConstMatrix (-(v 0:ℂ)^2/(1+3*(v 0:ℂ))) := by
  apply Matrix.ext
  intro i j
  change starLiteralMatrix v φ i j =
    (starDegreeBase v φ i j).eval (v 0:ℂ) + (-(v 0:ℂ)^2/(1+3*(v 0:ℂ)))
  unfold starLiteralMatrix starDegreeBase
  dsimp only
  simp only [neg_div,sub_eq_add_neg]
  by_cases h : i=j
  · simp only [if_pos h,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_mul,
      Polynomial.eval_X,Polynomial.eval_C]
  · by_cases hji : j=i+1
    · simp only [if_neg h,if_pos hji,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
    · by_cases hi : i=j+1
      · simp only [if_neg h,if_neg hji,if_pos hi,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
      · simp only [if_neg h,if_neg hji,if_neg hi,Polynomial.eval_zero]

theorem starDegreeGap_eval_literal (v : Fin 16→ℝ) (hv : 0≤ v 0) (θ : Fin 6→ℝ) :
    (starDegreeGap v θ).eval (v 0:ℂ) =
      (1+3*(v 0:ℂ))*((starLiteralMatrix v 0).det-(starLiteralMatrix v θ).det) := by
  have hp : (0:ℝ)<1+3*v 0 := by linarith
  have hx : (1+3*(v 0:ℂ))≠0 := by exact_mod_cast hp.ne'
  rw [starDegreeBase_eval_literal_add v 0,starDegreeBase_eval_literal_add v θ,
    starRankOne_det,starRankOne_det]
  change (Polynomial.evalRingHom (v 0:ℂ)) (starDegreeGap v θ)=_
  unfold starDegreeGap
  simp only [map_sub,map_mul,map_add,map_one,map_ofNat,map_pow,map_sum,RingHom.map_det,
    Astra2.StarRadialDegreeReductionV5.radial_map_row,Polynomial.coe_evalRingHom,Polynomial.eval_X]
  field_simp [hx] <;> ring

end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidFourAdjacent
open Polynomial Matrix
open scoped BigOperators Matrix

theorem starReciprocalDet_eval_literal (d : StarScalarData) (θ : Fin 6 → ℝ)
    (r : ℝ) (hr : 0<r) :
    ((starReciprocalMatrix d.v θ).det.eval (r:ℂ)) =
      (((r*(r+3))^6:ℝ):ℂ)*(starLiteralMatrix (starRadialAt d (1/r) (by positivity)).v θ).det := by
  change (Polynomial.evalRingHom (r:ℂ)) (starReciprocalMatrix d.v θ).det=_
  rw [RingHom.map_det,starReciprocalMatrix_eval_scale d θ r hr,Matrix.det_smul,Fintype.card_fin,
    ←Complex.ofReal_pow]
lemma starReciprocalGap_eval_literal (d : StarScalarData) (θ : Fin 6 → ℝ)
    (r : ℝ) (hr : 0<r) :
    (starReciprocalGap d.v θ).eval r =
      (r+3)^5*(r^7*(starRealPartPolynomial (starDegreeGap d.v θ)).eval (1/r)) := by
  let e := starRadialAt d (1/r) (by positivity)
  have he : e.v 0=1/r := starRadialAt_zero d _ _
  have HE : (starDegreeGap d.v θ).eval ((1/r:ℝ):ℂ) =
    (1+3*(e.v 0:ℂ))*((starLiteralMatrix e.v 0).det-(starLiteralMatrix e.v θ).det) := by
    calc
      _ = (starDegreeGap e.v θ).eval (e.v 0:ℂ) := by
        rw [he,show starDegreeGap e.v θ=starDegreeGap d.v θ from starDegreeGap_radialAt d θ _ _]
      _ = _ := starDegreeGap_eval_literal e.v (e.nonneg 0) θ
  have hp : (starRealPartPolynomial (starDegreeGap d.v θ)).eval (1/r) =
      (1+3*(1/r))*((starLiteralMatrix e.v 0).det.re-(starLiteralMatrix e.v θ).det.re) := by
    rw [starRealPartPolynomial_eval,HE,he]
    simp only [Complex.mul_re,Complex.add_re,Complex.sub_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.one_re,Complex.one_im,Complex.re_ofNat,Complex.im_ofNat,Complex.add_im,
      zero_mul,mul_zero,sub_zero,add_zero]
  have hq : (starReciprocalGap d.v θ).eval r =
      (r*(r+3))^6*((starLiteralMatrix e.v 0).det.re-(starLiteralMatrix e.v θ).det.re) := by
    unfold starReciprocalGap
    rw [starRealPartPolynomial_eval,Polynomial.eval_sub,
      starReciprocalDet_eval_literal d 0 r hr,starReciprocalDet_eval_literal d θ r hr]
    change _ = (r*(r+3))^6*((starLiteralMatrix e.v 0).det.re-(starLiteralMatrix e.v θ).det.re)
    simp only [Complex.mul_re,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    ring
  rw [hq,hp]
  field_simp [hr.ne'] <;> ring

end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidFourAdjacent
open Polynomial Matrix Equiv.Perm
open scoped BigOperators Matrix

lemma starPolynomialDet_colDegree {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (Polynomial ℂ)) (b : ι→ℕ)
    (h : ∀ i j,(A i j).natDegree≤ b j) : A.det.natDegree≤∑ j,b j := by
  rw [Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  refine Multiset.max_le_of_forall_le _ _ ?_
  simp only [forall_apply_eq_imp_iff,true_and,Function.comp_apply,
    Multiset.mem_map,exists_imp,Finset.mem_univ_val]
  intro g
  calc
    (Equiv.Perm.sign g • ∏ i : ι, A (g i) i).natDegree ≤
        (∏ i : ι,A (g i) i).natDegree := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign g) with sg|sg
      · rw [sg,one_smul]
      · rw [sg,Units.neg_smul,one_smul,Polynomial.natDegree_neg]
    _ ≤ ∑ i : ι,(A (g i) i).natDegree :=
      Polynomial.natDegree_prod_le Finset.univ _
    _ ≤ ∑ i : ι,b i := Finset.sum_le_sum fun i _=>h (g i) i

lemma starPolynomialDet_rowDegree {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (Polynomial ℂ)) (b : ι→ℕ)
    (h : ∀ i j,(A i j).natDegree≤ b i) : A.det.natDegree≤∑ i,b i := by
  rw [←Matrix.det_transpose]
  exact starPolynomialDet_colDegree Aᵀ b fun i j=>h j i

lemma starDegreeBase_entry_degree (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (i j : Fin 6) :
    (starDegreeBase v θ i j).natDegree≤1 := by
  unfold starDegreeBase
  dsimp only
  by_cases hij : i=j
  · simp only [if_pos hij]
    compute_degree
  · by_cases hji : j=i+1
    · simp only [if_neg hij,if_pos hji]
      compute_degree
    · by_cases h : i=j+1
      · simp only [if_neg hij,if_neg hji,if_pos h]
        compute_degree
      · simp [if_neg hij,if_neg hji,if_neg h]

lemma starDegreeBase_det_degree (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) :
    (starDegreeBase v θ).det.natDegree≤6 := by
  have H := starPolynomialDet_rowDegree (starDegreeBase v θ) (fun _=>1)
    (starDegreeBase_entry_degree v θ)
  simpa using H

lemma starDegreeBase_row_det_degree (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (j : Fin 6) :
    ((starDegreeBase v θ).updateRow j (fun _=>1)).det.natDegree≤5 := by
  have H := starPolynomialDet_rowDegree ((starDegreeBase v θ).updateRow j (fun _=>1))
      (fun i=>if i=j then 0 else 1) (by
        intro i k
        by_cases hi : i=j
        · subst i; simp [Matrix.updateRow,Function.update]
        · simpa [Matrix.updateRow,Function.update,hi] using starDegreeBase_entry_degree v θ i k)
  have E : (∑ i : Fin 6, if i=j then 0 else 1)=5 := by
    fin_cases j <;> decide
  omega

lemma starDegreeRow_sum_degree (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) :
    (∑ j, ((starDegreeBase v θ).updateRow j (fun _=>1)).det).natDegree≤5 := by
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  refine Multiset.max_le_of_forall_le _ _ ?_
  simp only [forall_apply_eq_imp_iff,true_and,Function.comp_apply,
    Multiset.mem_map,exists_imp,Finset.mem_univ_val]
  intro j
  exact starDegreeBase_row_det_degree v θ j

theorem starDegreeGap_degree_direct (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) :
    (starDegreeGap v θ).natDegree≤7 := by
  unfold starDegreeGap
  dsimp only
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact Polynomial.natDegree_mul_le_of_le (m:=1) (n:=6)
      (by compute_degree) (Polynomial.natDegree_sub_le_of_le (starDegreeBase_det_degree v 0)
        (starDegreeBase_det_degree v θ))
  · exact Polynomial.natDegree_mul_le_of_le (m:=2) (n:=5)
      (by compute_degree) (Polynomial.natDegree_sub_le_of_le (starDegreeRow_sum_degree v 0)
        (starDegreeRow_sum_degree v θ))
end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Polynomial Matrix
open scoped Matrix BigOperators
noncomputable def starFirstOrderOff (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (i : Fin 6) : ℂ :=
  let b : Fin 6 → ℂ := ![v 7,v 10,v 8,v 11,v 9,v 12]
  if i.val%2=0 then 1-b i*phase (θ i) else b i*phase (θ i)

noncomputable def starFirstOrderMatrix (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
  let d : Fin 6 → ℂ := ![v 1+v 12,v 2+v 10,v 3+v 10,v 4+v 11,v 5+v 11,v 6+v 12]
  fun i j=>if i=j then 1+d i else if j=i+1 then starFirstOrderOff v θ i
    else if i=j+1 then starFirstOrderOff v (-θ) j else 0

lemma starDegreeBase_firstOrder (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) :
    starDegreeBase v θ = 1+(Polynomial.X:Polynomial ℂ) • (starFirstOrderMatrix v θ).map Polynomial.C := by
  apply Matrix.ext
  intro i j
  change starDegreeBase v θ i j = (1:Matrix (Fin 6) (Fin 6) (Polynomial ℂ)) i j+
    Polynomial.X*Polynomial.C (starFirstOrderMatrix v θ i j)
  rw [Matrix.one_apply]
  unfold starDegreeBase starFirstOrderMatrix starFirstOrderOff phase
  dsimp only
  by_cases h : i=j
  · simp only [if_pos h,map_add,map_one]
  · by_cases hj : j=i+1
    · simp only [if_neg h,if_pos hj,zero_add]
    · by_cases hi : i=j+1
      · simp only [if_neg h,if_neg hj,if_pos hi,zero_add]
      · simp only [if_neg h,if_neg hj,if_neg hi,map_zero,mul_zero,zero_add]

lemma starPlainPhasePair (a u : ℝ) :
    (((a:ℂ)*phase u)*((a:ℂ)*phase (-u))).re = a^2 := by
  have E : ((a:ℂ)*phase u)*((a:ℂ)*phase (-u))=(a:ℂ)^2*(phase u*phase (-u)) := by ring
  rw [E,phase_unit,mul_one,←Complex.ofReal_pow,Complex.ofReal_re]

lemma starComplementPhasePair_real (a u : ℝ) :
    ((1-(a:ℂ)*phase u)*(1-(a:ℂ)*phase (-u))).re =
      1-2*a*Real.cos u+a^2 := by
  have E : (1-(a:ℂ)*phase u)*(1-(a:ℂ)*phase (-u))=
      1-(a:ℂ)*(phase u+phase (-u))+(a:ℂ)^2 := by
    calc
      _ = 1-(a:ℂ)*(phase u+phase (-u))+(a:ℂ)^2*(phase u*phase (-u)) := by ring
      _ = _ := by rw [phase_unit,mul_one]
  have H : ((a:ℂ)^2).re=a^2 := by rw [←Complex.ofReal_pow,Complex.ofReal_re]
  rw [E]
  simp only [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.one_re,phase_re,Real.cos_neg,zero_mul,sub_zero,H]
  ring

lemma starComplementPhasePair_min (a u : ℝ) (ha : 0≤ a) :
    ((1-(a:ℂ)*phase 0)*(1-(a:ℂ)*phase (-0))).re≤
      ((1-(a:ℂ)*phase u)*(1-(a:ℂ)*phase (-u))).re := by
  rw [starComplementPhasePair_real,starComplementPhasePair_real]
  have H := mul_nonneg ha (sub_nonneg.mpr (Real.cos_le_one u))
  simp only [Real.cos_zero,mul_one]
  nlinarith

lemma starPlainPhasePair_min (a u : ℝ) :
    (((a:ℂ)*phase 0)*((a:ℂ)*phase (-0))).re≤
      (((a:ℂ)*phase u)*((a:ℂ)*phase (-u))).re := by
  rw [starPlainPhasePair,starPlainPhasePair]

lemma starFirstOrderOff_pair (v : Fin 16 → ℝ) (hv : ∀ i,0≤ v i)
    (θ : Fin 6 → ℝ) (i : Fin 6) :
    (starFirstOrderOff v 0 i*starFirstOrderOff v (-0) i).re≤
      (starFirstOrderOff v θ i*starFirstOrderOff v (-θ) i).re := by
  fin_cases i
  · change ((1-(v 7:ℂ)*phase 0)*(1-(v 7:ℂ)*phase (-0))).re≤
      ((1-(v 7:ℂ)*phase (θ 0))*(1-(v 7:ℂ)*phase (-(θ 0)))).re
    exact starComplementPhasePair_min _ _ (hv 7)
  · change (((v 10:ℂ)*phase 0)*((v 10:ℂ)*phase (-0))).re≤
      (((v 10:ℂ)*phase (θ 1))*((v 10:ℂ)*phase (-(θ 1)))).re
    exact starPlainPhasePair_min _ _
  · change ((1-(v 8:ℂ)*phase 0)*(1-(v 8:ℂ)*phase (-0))).re≤
      ((1-(v 8:ℂ)*phase (θ 2))*(1-(v 8:ℂ)*phase (-(θ 2)))).re
    exact starComplementPhasePair_min _ _ (hv 8)
  · change (((v 11:ℂ)*phase 0)*((v 11:ℂ)*phase (-0))).re≤
      (((v 11:ℂ)*phase (θ 3))*((v 11:ℂ)*phase (-(θ 3)))).re
    exact starPlainPhasePair_min _ _
  · change ((1-(v 9:ℂ)*phase 0)*(1-(v 9:ℂ)*phase (-0))).re≤
      ((1-(v 9:ℂ)*phase (θ 4))*(1-(v 9:ℂ)*phase (-(θ 4)))).re
    exact starComplementPhasePair_min _ _ (hv 9)
  · change (((v 12:ℂ)*phase 0)*((v 12:ℂ)*phase (-0))).re≤
      (((v 12:ℂ)*phase (θ 5))*((v 12:ℂ)*phase (-(θ 5)))).re
    exact starPlainPhasePair_min _ _

lemma starFirstOrder_minor_two (v : Fin 16 → ℝ) (hv : ∀ i,0≤ v i)
    (θ : Fin 6 → ℝ) (i j : Fin 6) (hij : i≠j) :
    (starFirstOrderMatrix v θ i i*starFirstOrderMatrix v θ j j -
      starFirstOrderMatrix v θ i j*starFirstOrderMatrix v θ j i).re ≤
    (starFirstOrderMatrix v 0 i i*starFirstOrderMatrix v 0 j j -
      starFirstOrderMatrix v 0 i j*starFirstOrderMatrix v 0 j i).re := by
  have hc : ∀ i j : Fin 6,j=i+1→i≠j+1 := by decide
  by_cases hji : j=i+1
  · have hn := hc i j hji
    simp only [starFirstOrderMatrix,if_pos rfl,if_neg hij,if_neg (Ne.symm hij),if_pos hji,if_neg hn,Complex.sub_re]
    exact sub_le_sub_left (starFirstOrderOff_pair v hv θ i) _
  · by_cases hi : i=j+1
    · simp only [starFirstOrderMatrix,if_pos rfl,if_neg hij,if_neg (Ne.symm hij),if_pos hi,if_neg hji,Complex.sub_re]
      rw [mul_comm (starFirstOrderOff v (-θ) j),mul_comm (starFirstOrderOff v (-0) j)]
      exact sub_le_sub_left (starFirstOrderOff_pair v hv θ j) _
    · simp [starFirstOrderMatrix,hij,Ne.symm hij,hji,hi]

end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidFourAdjacent
open Polynomial Matrix
open scoped Matrix BigOperators
lemma starFirstOrder_minor_finset_two (v : Fin 16 → ℝ) (hv : ∀ i,0≤ v i)
    (θ : Fin 6 → ℝ) (s : Finset (Fin 6)) (hs : s.card=2) :
    (((starFirstOrderMatrix v θ).submatrix (Subtype.val : s→Fin 6)
      (Subtype.val : s→Fin 6)).det).re ≤
    (((starFirstOrderMatrix v 0).submatrix (Subtype.val : s→Fin 6)
      (Subtype.val : s→Fin 6)).det).re := by
  let e : Fin 2≃s := (Fintype.equivFinOfCardEq (show Fintype.card s=2 by simpa using hs)).symm
  have hij : (e 0).val≠(e 1).val := by
    intro h
    exact (by decide : (0:Fin 2)≠1) (e.injective (Subtype.ext h))
  rw [←Matrix.det_submatrix_equiv_self e ((starFirstOrderMatrix v θ).submatrix
      (Subtype.val : s→Fin 6) (Subtype.val : s→Fin 6)),
    ←Matrix.det_submatrix_equiv_self e ((starFirstOrderMatrix v 0).submatrix
      (Subtype.val : s→Fin 6) (Subtype.val : s→Fin 6))]
  simp only [Matrix.det_fin_two,Matrix.submatrix_apply]
  exact starFirstOrder_minor_two v hv θ (e 0).val (e 1).val hij

lemma starDegreeBase_coeff_two_compare (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    ((starDegreeBase v θ).det.coeff 2).re≤((starDegreeBase v 0).det.coeff 2).re := by
  rw [starDegreeBase_firstOrder v θ,starDegreeBase_firstOrder v 0,
    Matrix.coeff_det_one_add_X_smul_eq_sum_minors,Matrix.coeff_det_one_add_X_smul_eq_sum_minors,
    Complex.re_sum,Complex.re_sum]
  exact Finset.sum_le_sum fun s hs=>starFirstOrder_minor_finset_two v hv θ s
    (Finset.mem_powersetCard.mp hs).2

lemma starDegreeBase_eval_zero (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
    (Polynomial.evalRingHom (0:ℂ)).mapMatrix (starDegreeBase v θ)=1 := by
  rw [starDegreeBase_firstOrder]
  apply Matrix.ext
  intro i j
  change ((1+(Polynomial.X:Polynomial ℂ) • (starFirstOrderMatrix v θ).map Polynomial.C :
    Matrix (Fin 6) (Fin 6) (Polynomial ℂ)) i j).eval 0=(1:Matrix (Fin 6) (Fin 6) ℂ) i j
  by_cases h : i=j <;> simp [Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,
    smul_eq_mul,Matrix.one_apply,h]

lemma starDegreeBase_coeff_zero (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
    (starDegreeBase v θ).det.coeff 0=1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  change (Polynomial.evalRingHom (0:ℂ)) (starDegreeBase v θ).det=_
  rw [RingHom.map_det,starDegreeBase_eval_zero,Matrix.det_one]

lemma starDegreeBase_coeff_one_independent (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
    (starDegreeBase v θ).det.coeff 1=(starDegreeBase v 0).det.coeff 1 := by
  rw [starDegreeBase_firstOrder v θ,starDegreeBase_firstOrder v 0,
    Matrix.coeff_det_one_add_X_smul_one,Matrix.coeff_det_one_add_X_smul_one]
  simp [Matrix.trace,Matrix.diag,starFirstOrderMatrix]

lemma starDegreeBase_row_coeff_zero (v : Fin 16→ℝ) (θ : Fin 6→ℝ) (i : Fin 6) :
    ((starDegreeBase v θ).updateRow i (fun _=>1)).det.coeff 0 =
      ((1:Matrix (Fin 6) (Fin 6) ℂ).updateRow i (fun _=>1)).det := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  change (Polynomial.evalRingHom (0:ℂ)) ((starDegreeBase v θ).updateRow i (fun _=>1)).det=_
  rw [RingHom.map_det,Astra2.StarRadialDegreeReductionV5.radial_map_row,starDegreeBase_eval_zero]

/-- Compact direct proof of the first three original radial coefficients;
uses no six-port Fourier/PSD debt allocation, only actual 2×2 minors. -/
theorem starDegreeGap_low_two_direct (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i)
    (θ : Fin 6→ℝ) (n : ℕ) (hn : n≤2) : 0≤((starDegreeGap v θ).coeff n).re := by
  let Q := (starDegreeBase v 0).det-(starDegreeBase v θ).det
  let R := (∑ i, ((starDegreeBase v 0).updateRow i (fun _=>1)).det) -
    ∑ i, ((starDegreeBase v θ).updateRow i (fun _=>1)).det
  have q0 : Q.coeff 0=0 := by simp [Q,starDegreeBase_coeff_zero]
  have q1 : Q.coeff 1=0 := by simp [Q,starDegreeBase_coeff_one_independent]
  have q2 : 0≤(Q.coeff 2).re := by
    rw [show Q.coeff 2=((starDegreeBase v 0).det.coeff 2)-((starDegreeBase v θ).det.coeff 2)
      from Polynomial.coeff_sub _ _ _,Complex.sub_re]
    exact sub_nonneg.mpr (starDegreeBase_coeff_two_compare v hv θ)
  have r0 : R.coeff 0=0 := by
    simp [R,Polynomial.finsetSum_coeff,starDegreeBase_row_coeff_zero]
  have E : starDegreeGap v θ = Q + Polynomial.C 3*(Polynomial.X*Q)-Polynomial.X^2*R := by
    unfold starDegreeGap
    dsimp only
    change (1+3*Polynomial.X)*Q-Polynomial.X^2*R=_
    rw [Polynomial.C_ofNat]
    ring
  rw [E,Polynomial.coeff_sub,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow_mul']
  interval_cases n
  · simp [q0,Polynomial.coeff_X_mul_zero]
  · simp [q0,q1,Polynomial.coeff_X_mul]
  · simpa [q1,r0,Polynomial.coeff_X_mul] using q2
end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidFourAdjacent
open Polynomial
open scoped BigOperators

lemma starRealPartGap_degree_direct (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
    (starRealPartPolynomial (starDegreeGap v θ)).natDegree≤7 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [starRealPartPolynomial_coeff,Polynomial.coeff_eq_zero_of_natDegree_lt
    ((starDegreeGap_degree_direct v θ).trans_lt hn),Complex.zero_re]

lemma starReciprocalGap_eq_reflect_direct (d : StarScalarData) (θ : Fin 6→ℝ) :
    starReciprocalGap d.v θ =
      ((Polynomial.X:Polynomial ℝ)+3)^5 * (starRealPartPolynomial (starDegreeGap d.v θ)).reflect 7 := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (0:ℝ)).mono
  intro r hr
  have hr0 : 0<r := hr
  change (starReciprocalGap d.v θ).eval r=
    (((Polynomial.X:Polynomial ℝ)+3)^5 * (starRealPartPolynomial (starDegreeGap d.v θ)).reflect 7).eval r
  rw [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_ofNat,
    starReflect_seven_eval _ (starRealPartGap_degree_direct d.v θ) r hr0]
  exact starReciprocalGap_eval_literal d θ r hr0

lemma starReciprocalScale_degree_direct : (((Polynomial.X:Polynomial ℝ)+3)^5).natDegree≤5 := by
  apply Polynomial.natDegree_pow_le.trans
  rw [show (Polynomial.X:Polynomial ℝ)+3=Polynomial.X+Polynomial.C 3 from by simp [Polynomial.C_ofNat],
    Polynomial.natDegree_X_add_C]

/-- All reciprocal coefficients in the high band (degree≥10) can be
proved purely from the first two original coefficients, without any
PSD relation or Fourier debt certification. -/
theorem starReciprocalGap_coeff_high_direct (d : StarScalarData) (θ : Fin 6→ℝ)
    (n : ℕ) (hn : 10≤ n) :
    ((starReciprocalMatrix d.v θ).det.coeff n).re≤
      ((starReciprocalMatrix d.v 0).det.coeff n).re := by
  have H : 0≤(starReciprocalGap d.v θ).coeff n := by
    rw [starReciprocalGap_eq_reflect_direct d θ,Polynomial.coeff_mul]
    apply Finset.sum_nonneg
    intro a ha
    have Hsum : a.1+a.2=n := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
    by_cases hi : a.1≤5
    · apply mul_nonneg (starReciprocalScale_coeff_nonneg a.1)
      rw [Polynomial.coeff_reflect]
      by_cases hj : a.2≤7
      · rw [Polynomial.revAt_le hj,starRealPartPolynomial_coeff]
        exact starDegreeGap_low_two_direct d.v d.nonneg θ (7-a.2) (by omega)
      · rw [Polynomial.revAt_eq_self_of_lt (by omega : 7<a.2)]
        have hb : (starRealPartPolynomial (starDegreeGap d.v θ)).natDegree<a.2 :=
          (starRealPartGap_degree_direct d.v θ).trans_lt (by omega)
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hb]
    · have hb : (((Polynomial.X:Polynomial ℝ)+3)^5).natDegree<a.1 :=
        starReciprocalScale_degree_direct.trans_lt (by omega)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hb,zero_mul]
  unfold starReciprocalGap at H
  rw [starRealPartPolynomial_coeff,Polynomial.coeff_sub,Complex.sub_re] at H
  exact sub_nonneg.mp H

end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.ReciprocalCommunityDraftV1
open Astra2.BenzenoidFourAdjacent
open scoped Matrix BigOperators
theorem actual_community_reciprocal_band_4_direct : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro v θ hn h7 h8 h9 h10 h11 h12 h0 h1 h2
  dsimp only
  intro k hk
  let d : StarScalarData := ⟨v,hn,h7,h8,h9,h10,h11,h12⟩
  have E := starReciprocalGap_coeff_high_direct d θ k hk
  change ((starReciprocalMatrix v θ).det.coeff k).re≤
    ((starReciprocalMatrix v 0).det.coeff k).re at E
  unfold starReciprocalMatrix at E
  dsimp only at E ⊢
  exact E
end Astra2.ReciprocalCommunityDraftV1
end

theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H4 := Astra2.ReciprocalCommunityDraftV1.actual_community_reciprocal_band_4_direct
