import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Astra2.BenzenoidTwoAdjacent
noncomputable def phase (u : ℝ) : ℂ := Complex.exp ((u : ℂ)*Complex.I)
lemma phase_add (u v : ℝ) : phase (u+v)=phase u*phase v := by
  unfold phase
  rw [Complex.ofReal_add,add_mul,Complex.exp_add]
lemma phase_zero : phase 0=1 := by simp [phase]
lemma phase_unit (u : ℝ) : phase u*phase (-u)=1 := by
  rw [← phase_add,add_neg_cancel,phase_zero]
lemma phase_re (u : ℝ) : (phase u).re=Real.cos u := by simp [phase,Complex.exp_re,Complex.mul_re,Complex.mul_im]
lemma phase_im (u : ℝ) : (phase u).im=Real.sin u := by simp [phase,Complex.exp_im,Complex.mul_re,Complex.mul_im]
end Astra2.BenzenoidTwoAdjacent

namespace Astra2.BenzenoidFourAdjacent
open Matrix Polynomial
open scoped Matrix BigOperators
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

/- The exact denominator-cleared radial gap polynomial; the row-replacement
sum is the genuine rank-one determinant contribution. -/
noncomputable def starDegreeGap (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) : Polynomial ℂ :=
  let X : Polynomial ℂ := Polynomial.X
  let A (φ : Fin 6 → ℝ) := starDegreeBase v φ
  (1+3*X)*((A 0).det-(A θ).det) -
    X^2*(∑ i, ((A 0).updateRow i (fun _=>1)).det -
      ∑ i, ((A θ).updateRow i (fun _=>1)).det)

end Astra2.BenzenoidFourAdjacent

namespace Astra2.StarRadialDegreeReductionV5
open Matrix Polynomial
lemma radial_map_row (x : ℂ) (A : Matrix (Fin 6) (Fin 6) (Polynomial ℂ)) (i : Fin 6) :
    (Polynomial.evalRingHom x).mapMatrix (A.updateRow i (fun _=>1)) =
      ((Polynomial.evalRingHom x).mapMatrix A).updateRow i (fun _=>1) := by
  ext j k
  by_cases h : j=i
  · subst j; simp [RingHom.mapMatrix_apply,Matrix.updateRow,Function.update]
  · simp [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.updateRow,Function.update,h]

end Astra2.StarRadialDegreeReductionV5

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

/- Compact direct proof of the first three original radial coefficients;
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

open Matrix Polynomial Equiv.Perm
open scoped Matrix BigOperators


namespace Astra2.BenzenoidOneInterior
noncomputable def rgap (φ : ℝ) : ℝ := 1 - Real.cos φ

lemma rgap_nonneg (φ : ℝ) : 0 ≤ rgap φ := by
  exact sub_nonneg.mpr (Real.cos_le_one _)


end Astra2.BenzenoidOneInterior

namespace Astra2.BenzenoidTwoAdjacent
open Astra2.BenzenoidOneInterior
lemma rgap_neg (φ : ℝ) : rgap (-φ)=rgap φ := by simp [rgap]

lemma weighted_square_le (k l A B : ℝ) (hk : 1<k) (hl : (k-1)*(l-1)=1) :
    (A+B)^2≤k*A^2+l*B^2 := by
  have hh : 0≤(k-1)*(k*A^2+l*B^2-(A+B)^2) := by
    calc
      _ = ((k-1)*A-B)^2 + ((k-1)*(l-1)-1)*B^2 := by ring
      _ ≥ 0 := by rw [hl,sub_self,zero_mul,add_zero]; exact sq_nonneg _
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (by linarith))

lemma rgap_weighted_add (k l u v : ℝ) (hk : 1<k) (hl : 1<l)
    (hrel : (k-1)*(l-1)=1) :
    rgap (u+v)≤k*rgap u+l*rgap v := by
  have h (x : ℝ) : rgap x=2*Real.sin (x/2)^2 := by
    have hc := Real.cos_two_mul (x/2)
    have hs := Real.sin_sq_add_cos_sq (x/2)
    rw [show 2*(x/2)=x by ring] at hc
    unfold rgap
    linarith
  rw [h,h,h,show (u+v)/2=u/2+v/2 by ring,Real.sin_add]
  have hw := weighted_square_le k l
      (Real.sin (u/2)*Real.cos (v/2)) (Real.cos (u/2)*Real.sin (v/2)) hk hrel
  have h₁ : (Real.sin (u/2)*Real.cos (v/2))^2≤Real.sin (u/2)^2 := by
    rw [mul_pow]
    simpa using mul_le_mul_of_nonneg_left (Real.cos_sq_le_one (v/2)) (sq_nonneg (Real.sin (u/2)))
  have h₂ : (Real.cos (u/2)*Real.sin (v/2))^2≤Real.sin (v/2)^2 := by
    rw [mul_pow]
    simpa using mul_le_mul_of_nonneg_right (Real.cos_sq_le_one (u/2)) (sq_nonneg (Real.sin (v/2)))
  have h₃ := mul_le_mul_of_nonneg_left h₁ (by linarith : 0≤k)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (by linarith : 0≤l)
  linarith


end Astra2.BenzenoidTwoAdjacent

namespace Astra2.BenzenoidTwoAdjacent
open Astra2.BenzenoidOneInterior
lemma phase_gap (u : ℝ) : (2:ℂ)-phase u-phase (-u)=((2*rgap u:ℝ):ℂ) := by
  apply Complex.ext
  · simp only [Complex.sub_re,Complex.re_ofNat,phase_re,Real.cos_neg,Complex.ofReal_re,rgap]
    ring
  · simp only [Complex.sub_im,Complex.im_ofNat,phase_im,Real.sin_neg,Complex.ofReal_im]
    ring


end Astra2.BenzenoidTwoAdjacent

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

/- Weighted angular triangle bound; the exact coefficient is the sum
of positive weights divided by the particular weight. -/
lemma star_gap_two (a b u v : ℝ) (ha : 0<a) (hb : 0<b) :
    rgap (u+v)≤((a+b)/a)*rgap u+((a+b)/b)*rgap v := by
  apply rgap_weighted_add
  · exact (lt_div_iff₀ ha).mpr (by linarith)
  · exact (lt_div_iff₀ hb).mpr (by linarith)
  · field_simp [ha.ne', hb.ne'] <;> ring

/- Genuine signed three-angle compensation uses the same weighted
Cauchy inequality, not an unweighted replacement. -/
lemma star_gap_three (a b c u v w : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    rgap (u+v+w)≤((a+b+c)/a)*rgap u+((a+b+c)/b)*rgap v+((a+b+c)/c)*rgap w := by
  have H := star_gap_two (a+b) c (u+v) w (by positivity) hc
  have G := star_gap_two a b u v ha hb
  have hp : 0≤(a+b+c)/(a+b) := by positivity
  calc
    _ ≤ _ := H
    _ ≤ ((a+b+c)/(a+b))*(((a+b)/a)*rgap u+((a+b)/b)*rgap v)+((a+b+c)/c)*rgap w :=
      add_le_add (mul_le_mul_of_nonneg_left G hp) le_rfl
    _ = _ := by
      have hab : a+b ≠ 0 := by positivity
      field_simp [ha.ne',hb.ne',hc.ne',hab] <;> ring

/- Scale a donor with an exact real capacity and nonnegative gap. -/
lemma star_scaled_charge (n p c w z : ℝ) (hn : 0≤n) (hp : 0≤p) (hc : 0≤c)
    (hw : 0≤w) (h : n≤c*p) :
    w*n*rgap z ≤ (w*c)*p*rgap z := by
  have g := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hw) (rgap_nonneg z)
  simpa [mul_assoc] using g

end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.StarGenericReflectionV1 Matrix Polynomial
open scoped Matrix BigOperators
noncomputable def starWheelBorder (A : Matrix (Fin 6) (Fin 6) (Polynomial ℂ)) :
    Matrix (Fin 6 ⊕ Fin 1) (Fin 6 ⊕ Fin 1) (Polynomial ℂ) :=
  Matrix.fromBlocks A (Matrix.of fun _ _=>Polynomial.X)
    (Matrix.of fun _ _=>Polynomial.X) (Matrix.of fun _ _=>1+3*Polynomial.X)

lemma starWheelBorder_eval_det (A : Matrix (Fin 6) (Fin 6) (Polynomial ℂ))
    (r : ℂ) (hr : 1+3*r≠0) :
    (starWheelBorder A).det.eval r =
      (1+3*r)*(A.det.eval r)-r^2*∑ i, ((A.updateRow i (fun _=>1)).det).eval r := by
  let M := (Polynomial.evalRingHom r).mapMatrix A
  let L : Matrix (Fin 6) (Fin 1) ℂ := Matrix.of fun _ _=>r
  let R : Matrix (Fin 1) (Fin 6) ℂ := Matrix.of fun _ _=>r
  let D : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _=>1+3*r
  let E : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _=>(1+3*r)⁻¹
  have E1 : E*D=1 := by
    ext i j
    fin_cases i <;> fin_cases j
    simp [E,D,Matrix.mul_apply,Fin.sum_univ_one,hr]
  have E2 : D*E=1 := by
    ext i j
    fin_cases i <;> fin_cases j
    simp [E,D,Matrix.mul_apply,Fin.sum_univ_one,hr]
  letI : Invertible D := ⟨E,E1,E2⟩
  have H : (Polynomial.evalRingHom r).mapMatrix (starWheelBorder A)=Matrix.fromBlocks M L R D := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp [starWheelBorder,M,L,R,D,RingHom.mapMatrix_apply,Matrix.of_apply]
  have Hd : D.det=1+3*r := by simp [D,Matrix.det_fin_one]
  have Hs : M-L*⅟D*R=M+(Matrix.of fun _ _=>-(r^2/(1+3*r)) : Matrix (Fin 6) (Fin 6) ℂ) := by
    change M-L*E*R=_
    ext i j
    simp [L,E,R,Matrix.sub_apply,Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_one,Matrix.of_apply]
    ring
  change (Polynomial.evalRingHom r) (starWheelBorder A).det=_
  rw [RingHom.map_det,H,Matrix.det_fromBlocks₂₂,Hd,Hs,reciprocalRankOne_det]
  have hm : M.det=A.det.eval r := by
    change ((Polynomial.evalRingHom r).mapMatrix A).det=(Polynomial.evalRingHom r) A.det
    rw [RingHom.map_det]
  have hrow (i : Fin 6) : (M.updateRow i (fun _=>1)).det=((A.updateRow i (fun _=>1)).det).eval r := by
    change ((Polynomial.evalRingHom r).mapMatrix A |>.updateRow i (fun _=>1)).det=
      (Polynomial.evalRingHom r) (A.updateRow i (fun _=>1)).det
    rw [RingHom.map_det,reciprocalMapRow]
  rw [hm]
  simp only [hrow]
  field_simp [hr] <;> ring

theorem starWheelBorder_det (A : Matrix (Fin 6) (Fin 6) (Polynomial ℂ)) :
    (starWheelBorder A).det=(1+3*Polynomial.X)*A.det-
      Polynomial.X^2*∑ i, (A.updateRow i (fun _=>1)).det := by
  apply Polynomial.eq_of_infinite_eval_eq
  have H : Set.Infinite (({(-1/3:ℂ)} : Set ℂ)ᶜ) := (Set.toFinite _).infinite_compl
  apply H.mono
  intro r hr
  have h : 1+3*r≠0 := by
    intro e
    apply hr
    simp only [Set.mem_singleton_iff]
    linear_combination (1/3:ℂ)*e
  change (starWheelBorder A).det.eval r=_
  rw [starWheelBorder_eval_det A r h]
  simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,
    Polynomial.eval_ofNat,Polynomial.eval_X,Polynomial.eval_pow,Polynomial.eval_finsetSum]

theorem starWheelBorder_original_gap (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
    (starWheelBorder (starDegreeBase v 0)).det-
      (starWheelBorder (starDegreeBase v θ)).det=starDegreeGap v θ := by
  rw [starWheelBorder_det,starWheelBorder_det]
  unfold starDegreeGap
  dsimp only
  ring
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix Polynomial
open scoped Matrix BigOperators
noncomputable def starWheelFirstOrder (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
    Matrix (Fin 6 ⊕ Fin 1) (Fin 6 ⊕ Fin 1) ℂ :=
  Matrix.fromBlocks (starFirstOrderMatrix v θ)
    (Matrix.of fun _ _=>1) (Matrix.of fun _ _=>1) (Matrix.of fun _ _=>3)

noncomputable def starWheelSeven (v : Fin 16→ℝ) (θ : Fin 6→ℝ) : Matrix (Fin 7) (Fin 7) ℂ :=
  (starWheelFirstOrder v θ).submatrix (finSumFinEquiv : Fin 6⊕Fin 1≃Fin 7).symm
    (finSumFinEquiv : Fin 6⊕Fin 1≃Fin 7).symm

lemma starWheelBorder_firstOrder (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
    starWheelBorder (starDegreeBase v θ)=1+(Polynomial.X:Polynomial ℂ) • (starWheelFirstOrder v θ).map Polynomial.C := by
  apply Matrix.ext
  intro i j
  rcases i with i|i <;> rcases j with j|j
  · have H := congrArg (fun A : Matrix (Fin 6) (Fin 6) (Polynomial ℂ)=>A i j) (starDegreeBase_firstOrder v θ)
    by_cases h : i=j
    · simpa [starWheelBorder,starWheelFirstOrder,Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,
        Matrix.one_apply,h,smul_eq_mul] using H
    · simpa [starWheelBorder,starWheelFirstOrder,Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,
        Matrix.one_apply,h,smul_eq_mul] using H
  · simp [starWheelBorder,starWheelFirstOrder,Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,
      Matrix.one_apply,smul_eq_mul]
  · simp [starWheelBorder,starWheelFirstOrder,Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,
      Matrix.one_apply,smul_eq_mul]
  · fin_cases i <;> fin_cases j
    simp [starWheelBorder,starWheelFirstOrder,Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,
      Matrix.one_apply,smul_eq_mul,Polynomial.C_ofNat] <;> ring

lemma starWheelBorder_coeff_principal (v : Fin 16→ℝ) (θ : Fin 6→ℝ) (n : ℕ) :
    (starWheelBorder (starDegreeBase v θ)).det.coeff n =
    ∑ s ∈ (Finset.univ : Finset (Fin 7)).powersetCard n,
      ((starWheelSeven v θ).submatrix (Subtype.val : s→Fin 7) (Subtype.val : s→Fin 7)).det := by
  let e : Fin 7≃Fin 6⊕Fin 1 := (finSumFinEquiv : Fin 6⊕Fin 1≃Fin 7).symm
  have E : ((1+(Polynomial.X:Polynomial ℂ) • (starWheelFirstOrder v θ).map Polynomial.C :
      Matrix (Fin 6⊕Fin 1) (Fin 6⊕Fin 1) (Polynomial ℂ)).submatrix e e) =
      1+(Polynomial.X:Polynomial ℂ) • (starWheelSeven v θ).map Polynomial.C := by
    apply Matrix.ext
    intro i j
    change (1+(Polynomial.X:Polynomial ℂ) • (starWheelFirstOrder v θ).map Polynomial.C :
      Matrix (Fin 6⊕Fin 1) (Fin 6⊕Fin 1) (Polynomial ℂ)) (e i) (e j) = _
    by_cases hij : i=j
    · have h : e i=e j:=congrArg e hij
      simp [starWheelSeven,e,Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,Matrix.one_apply,
        Matrix.submatrix_apply,hij,h,smul_eq_mul]
    · have h : e i≠e j := fun z=>hij (e.injective z)
      simp [starWheelSeven,e,Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,Matrix.one_apply,
        Matrix.submatrix_apply,hij,h,smul_eq_mul]
  rw [starWheelBorder_firstOrder,←Matrix.det_submatrix_equiv_self e,E,Matrix.coeff_det_one_add_X_smul_eq_sum_minors]

theorem starWheel_original_coeff_of_principal_compare (v : Fin 16→ℝ) (θ : Fin 6→ℝ) (n : ℕ)
    (h : ∀ s ∈ (Finset.univ : Finset (Fin 7)).powersetCard n,
      (((starWheelSeven v θ).submatrix (Subtype.val : s→Fin 7) (Subtype.val : s→Fin 7)).det).re≤
      (((starWheelSeven v 0).submatrix (Subtype.val : s→Fin 7) (Subtype.val : s→Fin 7)).det).re) :
    0≤((starDegreeGap v θ).coeff n).re := by
  rw [←starWheelBorder_original_gap,Polynomial.coeff_sub,Complex.sub_re,
    starWheelBorder_coeff_principal,starWheelBorder_coeff_principal,Complex.re_sum,Complex.re_sum]
  exact sub_nonneg.mpr (Finset.sum_le_sum h)
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
noncomputable def starWheelSevenExplicit (v : Fin 16→ℝ) (φ : Fin 6→ℝ) : Matrix (Fin 7) (Fin 7) ℂ :=
  !![1+(v 1:ℂ)+(v 12:ℂ), 1-(v 7:ℂ)*phase (φ 0), 0, 0, 0, (v 12:ℂ)*phase (-(φ 5)), 1;
    1-(v 7:ℂ)*phase (-(φ 0)), 1+(v 2:ℂ)+(v 10:ℂ), (v 10:ℂ)*phase (φ 1), 0, 0, 0, 1;
    0, (v 10:ℂ)*phase (-(φ 1)), 1+(v 3:ℂ)+(v 10:ℂ), 1-(v 8:ℂ)*phase (φ 2), 0, 0, 1;
    0, 0, 1-(v 8:ℂ)*phase (-(φ 2)), 1+(v 4:ℂ)+(v 11:ℂ), (v 11:ℂ)*phase (φ 3), 0, 1;
    0, 0, 0, (v 11:ℂ)*phase (-(φ 3)), 1+(v 5:ℂ)+(v 11:ℂ), 1-(v 9:ℂ)*phase (φ 4), 1;
    (v 12:ℂ)*phase (φ 5), 0, 0, 0, 1-(v 9:ℂ)*phase (-(φ 4)), 1+(v 6:ℂ)+(v 12:ℂ), 1;
    1, 1, 1, 1, 1, 1, 3]
lemma starWheelSeven_eq_explicit (v : Fin 16→ℝ) (φ : Fin 6→ℝ) :
    starWheelSeven v φ=starWheelSevenExplicit v φ := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> first
  | rfl
  | change 1+((v 1:ℂ)+(v 12:ℂ))=1+(v 1:ℂ)+(v 12:ℂ); ring
  | change 1+((v 2:ℂ)+(v 10:ℂ))=1+(v 2:ℂ)+(v 10:ℂ); ring
  | change 1+((v 3:ℂ)+(v 10:ℂ))=1+(v 3:ℂ)+(v 10:ℂ); ring
  | change 1+((v 4:ℂ)+(v 11:ℂ))=1+(v 4:ℂ)+(v 11:ℂ); ring
  | change 1+((v 5:ℂ)+(v 11:ℂ))=1+(v 5:ℂ)+(v 11:ℂ); ring
  | change 1+((v 6:ℂ)+(v 12:ℂ))=1+(v 6:ℂ)+(v 12:ℂ); ring
end Astra2.BenzenoidFourAdjacent

namespace Astra2.BenzenoidFourAdjacent
open Matrix
open scoped Matrix BigOperators
lemma starFourth_det_four_explicit (A : Matrix (Fin 4) (Fin 4) ℂ) :
    A.det =
    A 0 0*A 1 1*A 2 2*A 3 3
    -A 0 0*A 1 1*A 2 3*A 3 2
    -A 0 0*A 1 2*A 2 1*A 3 3
    +A 0 0*A 1 2*A 2 3*A 3 1
    +A 0 0*A 1 3*A 2 1*A 3 2
    -A 0 0*A 1 3*A 2 2*A 3 1
    -A 0 1*A 1 0*A 2 2*A 3 3
    +A 0 1*A 1 0*A 2 3*A 3 2
    +A 0 1*A 1 2*A 2 0*A 3 3
    -A 0 1*A 1 2*A 2 3*A 3 0
    -A 0 1*A 1 3*A 2 0*A 3 2
    +A 0 1*A 1 3*A 2 2*A 3 0
    +A 0 2*A 1 0*A 2 1*A 3 3
    -A 0 2*A 1 0*A 2 3*A 3 1
    -A 0 2*A 1 1*A 2 0*A 3 3
    +A 0 2*A 1 1*A 2 3*A 3 0
    +A 0 2*A 1 3*A 2 0*A 3 1
    -A 0 2*A 1 3*A 2 1*A 3 0
    -A 0 3*A 1 0*A 2 1*A 3 2
    +A 0 3*A 1 0*A 2 2*A 3 1
    +A 0 3*A 1 1*A 2 0*A 3 2
    -A 0 3*A 1 1*A 2 2*A 3 0
    -A 0 3*A 1 2*A 2 0*A 3 1
    +A 0 3*A 1 2*A 2 1*A 3 0 := by
  have h00 : (0:Fin 4).succAbove (0:Fin 3)=(1:Fin 4) := by decide
  have h01 : (0:Fin 4).succAbove (1:Fin 3)=(2:Fin 4) := by decide
  have h02 : (0:Fin 4).succAbove (2:Fin 3)=(3:Fin 4) := by decide
  have h10 : (1:Fin 4).succAbove (0:Fin 3)=(0:Fin 4) := by decide
  have h11 : (1:Fin 4).succAbove (1:Fin 3)=(2:Fin 4) := by decide
  have h12 : (1:Fin 4).succAbove (2:Fin 3)=(3:Fin 4) := by decide
  have h20 : (2:Fin 4).succAbove (0:Fin 3)=(0:Fin 4) := by decide
  have h21 : (2:Fin 4).succAbove (1:Fin 3)=(1:Fin 4) := by decide
  have h22 : (2:Fin 4).succAbove (2:Fin 3)=(3:Fin 4) := by decide
  have h30 : (3:Fin 4).succAbove (0:Fin 3)=(0:Fin 4) := by decide
  have h31 : (3:Fin 4).succAbove (1:Fin 3)=(1:Fin 4) := by decide
  have h32 : (3:Fin 4).succAbove (2:Fin 3)=(2:Fin 4) := by decide
  have s2 : (2:Fin 3).succ=(3:Fin 4) := rfl
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.succ_zero_eq_one,Fin.succ_one_eq_two,s2,
    Matrix.det_fin_three,Matrix.submatrix_apply,Fin.val_zero,Fin.val_succ,Fin.val_eq_zero,
    h00,h01,h02,h10,h11,h12,h20,h21,h22,h30,h31,h32]
  norm_num <;> ring

/- On a chordless support with no three- or four-cycle, the only nonzero
permutations are fixed points and disjoint edge transpositions. The
determinant is the three products of 2×2 principal minors minus twice the
diagonal product. -/

end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Matrix
open scoped Matrix BigOperators
noncomputable def starWheelDetFourPoly (A : Matrix (Fin 4) (Fin 4) ℂ) : ℂ :=
    A 0 0*A 1 1*A 2 2*A 3 3
    -A 0 0*A 1 1*A 2 3*A 3 2
    -A 0 0*A 1 2*A 2 1*A 3 3
    +A 0 0*A 1 2*A 2 3*A 3 1
    +A 0 0*A 1 3*A 2 1*A 3 2
    -A 0 0*A 1 3*A 2 2*A 3 1
    -A 0 1*A 1 0*A 2 2*A 3 3
    +A 0 1*A 1 0*A 2 3*A 3 2
    +A 0 1*A 1 2*A 2 0*A 3 3
    -A 0 1*A 1 2*A 2 3*A 3 0
    -A 0 1*A 1 3*A 2 0*A 3 2
    +A 0 1*A 1 3*A 2 2*A 3 0
    +A 0 2*A 1 0*A 2 1*A 3 3
    -A 0 2*A 1 0*A 2 3*A 3 1
    -A 0 2*A 1 1*A 2 0*A 3 3
    +A 0 2*A 1 1*A 2 3*A 3 0
    +A 0 2*A 1 3*A 2 0*A 3 1
    -A 0 2*A 1 3*A 2 1*A 3 0
    -A 0 3*A 1 0*A 2 1*A 3 2
    +A 0 3*A 1 0*A 2 2*A 3 1
    +A 0 3*A 1 1*A 2 0*A 3 2
    -A 0 3*A 1 1*A 2 2*A 3 0
    -A 0 3*A 1 2*A 2 0*A 3 1
    +A 0 3*A 1 2*A 2 1*A 3 0
lemma starWheelDetFour_eq (A : Matrix (Fin 4) (Fin 4) ℂ) :
    A.det=starWheelDetFourPoly A := starFourth_det_four_explicit A

noncomputable def starWheelSlice5 (A : Matrix (Fin 5) (Fin 5) ℂ) (j : Fin 5) : ℂ :=
  (-1)^(j:ℕ)*A 0 j*starWheelDetFourPoly (A.submatrix Fin.succ j.succAbove)
noncomputable def starWheelSlice6 (A : Matrix (Fin 6) (Fin 6) ℂ) (j : Fin 6) (k : Fin 5) : ℂ :=
  (-1)^(j:ℕ)*A 0 j*starWheelSlice5 (A.submatrix Fin.succ j.succAbove) k
noncomputable def starWheelSlice7 (A : Matrix (Fin 7) (Fin 7) ℂ) (j : Fin 7) (k : Fin 6) (l : Fin 5) : ℂ :=
  (-1)^(j:ℕ)*A 0 j*starWheelSlice6 (A.submatrix Fin.succ j.succAbove) k l

lemma starWheelDetFive_slices (A : Matrix (Fin 5) (Fin 5) ℂ) :
    A.det=∑ j,starWheelSlice5 A j := by
  rw [Matrix.det_succ_row_zero]
  simp only [starWheelDetFour_eq,starWheelSlice5]

lemma starWheelDetSix_slices (A : Matrix (Fin 6) (Fin 6) ℂ) :
    A.det=∑ j,∑ k,starWheelSlice6 A j k := by
  rw [Matrix.det_succ_row_zero]
  simp only [starWheelDetFive_slices,Finset.mul_sum,starWheelSlice6]

lemma starWheelDetSeven_slices (A : Matrix (Fin 7) (Fin 7) ℂ) :
    A.det=∑ j,∑ k,∑ l,starWheelSlice7 A j k l := by
  rw [Matrix.det_succ_row_zero]
  simp only [starWheelDetSix_slices,Finset.mul_sum,starWheelSlice7]
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Matrix
open scoped Matrix BigOperators
noncomputable def starWheelDetThreePoly (A : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  A 0 0*A 1 1*A 2 2-A 0 0*A 1 2*A 2 1-A 0 1*A 1 0*A 2 2
  +A 0 1*A 1 2*A 2 0+A 0 2*A 1 0*A 2 1-A 0 2*A 1 1*A 2 0
lemma starWheelDetThree_eq (A : Matrix (Fin 3) (Fin 3) ℂ) : A.det=starWheelDetThreePoly A := by
  simp [Matrix.det_fin_three,starWheelDetThreePoly] <;> ring
noncomputable def starWheelSlice4Deep (A : Matrix (Fin 4) (Fin 4) ℂ) (l : Fin 4) : ℂ :=
  (-1)^(l:ℕ)*A 0 l*starWheelDetThreePoly (A.submatrix Fin.succ l.succAbove)
noncomputable def starWheelSlice5Deep (A : Matrix (Fin 5) (Fin 5) ℂ) (k : Fin 5) (l : Fin 4) : ℂ :=
  (-1)^(k:ℕ)*A 0 k*starWheelSlice4Deep (A.submatrix Fin.succ k.succAbove) l
noncomputable def starWheelSlice6Deep (A : Matrix (Fin 6) (Fin 6) ℂ) (j : Fin 6) (k : Fin 5) (l : Fin 4) : ℂ :=
  (-1)^(j:ℕ)*A 0 j*starWheelSlice5Deep (A.submatrix Fin.succ j.succAbove) k l
noncomputable def starWheelSlice7Deep (A : Matrix (Fin 7) (Fin 7) ℂ) (i : Fin 7) (j : Fin 6) (k : Fin 5) (l : Fin 4) : ℂ :=
  (-1)^(i:ℕ)*A 0 i*starWheelSlice6Deep (A.submatrix Fin.succ i.succAbove) j k l
lemma starWheelSlice4Deep_eq (A : Matrix (Fin 4) (Fin 4) ℂ) :
    starWheelDetFourPoly A=∑ l,starWheelSlice4Deep A l := by
  rw [←starWheelDetFour_eq,Matrix.det_succ_row_zero]
  simp only [starWheelDetThree_eq,starWheelSlice4Deep]
lemma starWheelSlice5Deep_eq (A : Matrix (Fin 5) (Fin 5) ℂ) (k : Fin 5) :
    starWheelSlice5 A k=∑ l,starWheelSlice5Deep A k l := by
  simp only [starWheelSlice5,starWheelSlice4Deep_eq,Finset.mul_sum,starWheelSlice5Deep]
lemma starWheelSlice6Deep_eq (A : Matrix (Fin 6) (Fin 6) ℂ) (j : Fin 6) (k : Fin 5) :
    starWheelSlice6 A j k=∑ l,starWheelSlice6Deep A j k l := by
  simp only [starWheelSlice6,starWheelSlice5Deep_eq,Finset.mul_sum,starWheelSlice6Deep]
lemma starWheelSlice7Deep_eq (A : Matrix (Fin 7) (Fin 7) ℂ) (i : Fin 7) (j : Fin 6) (k : Fin 5) :
    starWheelSlice7 A i j k=∑ l,starWheelSlice7Deep A i j k l := by
  simp only [starWheelSlice7,starWheelSlice6Deep_eq,Finset.mul_sum,starWheelSlice7Deep]
end Astra2.BenzenoidFourAdjacent

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

/- Exact normalized variables: X,a0,b0,a1,b1,a2,b2,s0,s1,s2,m0,m1,m2,p0,p1,p2.
p_i are nonnegative PSD gaps. Algebraic relation to a_i b_i-s_i² is
not required for this angular certificate; it is used separately. -/
structure StarScalarData where
  v : Fin 16 → ℝ
  nonneg : ∀ i, 0≤v i
  hs0 : v 7 ≤ 1/2
  hs1 : v 8 ≤ 1/2
  hs2 : v 9 ≤ 1/2
  hm0 : v 10 ≤ 1
  hm1 : v 11 ≤ 1
  hm2 : v 12 ≤ 1

noncomputable def starProd (v : Fin 16 → ℝ) : List (Fin 16) → ℝ
  | [] => 1
  | i::l => v i * starProd v l

lemma starProd_nonneg (d : StarScalarData) (l : List (Fin 16)) : 0≤ starProd d.v l := by
  induction l with
  | nil => simp [starProd]
  | cons i l ih => exact mul_nonneg (d.nonneg i) ih

noncomputable def starCap (d : StarScalarData) (i : Fin 16) : ℝ :=
  if 7 ≤ i.val ∧ i.val < 10 then 1/2 else if 10 ≤ i.val ∧ i.val < 13 then 1 else d.v i

lemma starCap_bound (d : StarScalarData) (i : Fin 16) : d.v i ≤ starCap d i := by
  fin_cases i <;> norm_num [starCap]
  all_goals first | exact d.hs0 | exact d.hs1 | exact d.hs2 | exact d.hm0 | exact d.hm1 | exact d.hm2

lemma starCap_nonneg (d : StarScalarData) (i : Fin 16) : 0≤ starCap d i :=
  (d.nonneg i).trans (starCap_bound d i)

lemma starProd_cap (d : StarScalarData) (l : List (Fin 16)) :
    starProd d.v l ≤ starProd (starCap d) l := by
  induction l with
  | nil => simp [starProd]
  | cons i l ih =>
    exact mul_le_mul (starCap_bound d i) ih (starProd_nonneg d l) (starCap_nonneg d i)

noncomputable def starAngle (θ : Fin 6 → ℝ) : List (Fin 6 × ℤ) → ℝ
  | [] => 0
  | (i,j)::l => (j:ℝ)*θ i + starAngle θ l

noncomputable def starTerm (d : StarScalarData) (θ : Fin 6 → ℝ)
    (l : List (Fin 16)) (q : List (Fin 6 × ℤ)) : ℝ :=
  starProd d.v l * rgap (starAngle θ q)

lemma starTerm_nonneg (d : StarScalarData) (θ : Fin 6 → ℝ)
    (l : List (Fin 16)) (q : List (Fin 6 × ℤ)) : 0≤ starTerm d θ l q :=
  mul_nonneg (starProd_nonneg d l) (rgap_nonneg _)

lemma starProduct_drop (d : StarScalarData) (l q e : List (Fin 16)) (c : ℝ)
    (h : starProd d.v l = starProd d.v q * starProd d.v e)
    (hc : starProd (starCap d) e ≤ c) :
    starProd d.v l ≤ c*starProd d.v q := by
  rw [h,mul_comm c]
  exact mul_le_mul_of_nonneg_left ((starProd_cap d e).trans hc) (starProd_nonneg d q)

end Astra2.BenzenoidFourAdjacent

namespace Astra2.BenzenoidFourAdjacent

abbrev StarTermRow := ℕ × List (Fin 16) × List (Fin 6 × ℤ)

noncomputable def starTermsSum (d : StarScalarData) (θ : Fin 6 → ℝ) :
    List StarTermRow → ℝ
  | [] => 0
  | (c,l,q)::r => (c:ℝ)*starTerm d θ l q + starTermsSum d θ r

lemma starTermsSum_nonneg (d : StarScalarData) (θ : Fin 6 → ℝ) (r : List StarTermRow) :
    0≤ starTermsSum d θ r := by
  induction r with
  | nil => simp [starTermsSum]
  | cons h r ih =>
    rcases h with ⟨c,l,q⟩
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (starTerm_nonneg d θ l q)) ih

lemma starTermsSum_append (d : StarScalarData) (θ : Fin 6 → ℝ) (l r : List StarTermRow) :
    starTermsSum d θ (l++r)=starTermsSum d θ l+starTermsSum d θ r := by
  induction l with
  | nil => simp [starTermsSum]
  | cons h l ih =>
    rcases h with ⟨c,l',q⟩
    simp only [List.cons_append,starTermsSum,ih]
    ring

end Astra2.BenzenoidFourAdjacent

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped BigOperators

lemma starProd_append (v : Fin 16 → ℝ) (l r : List (Fin 16)) :
    starProd v (l++r)=starProd v l*starProd v r := by
  induction l with
  | nil => simp [starProd]
  | cons i l ih => simp [starProd,ih,mul_assoc]

lemma starProd_perm (v : Fin 16 → ℝ) {l r : List (Fin 16)} (h : l.Perm r) :
    starProd v l=starProd v r := by
  induction h with
  | nil => rfl
  | cons i h ih => simp [starProd,ih]
  | swap i j l => simp [starProd]; ring
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

def starPhaseCoeff (r : List (Fin 6 × ℤ)) (i : Fin 6) : ℤ :=
  ((r.filter fun p => p.1=i).map Prod.snd).sum

lemma starPhaseCoeff_append (l r : List (Fin 6 × ℤ)) (i : Fin 6) :
    starPhaseCoeff (l++r) i=starPhaseCoeff l i+starPhaseCoeff r i := by
  simp [starPhaseCoeff,List.filter_append,List.map_append,List.sum_append]

/- Relation between literal signed angular words and their canonical
integer coefficient vector, useful as an independently checked
certificate normalization. -/
lemma starAngle_coeff_sum (θ : Fin 6 → ℝ) (r : List (Fin 6 × ℤ)) :
    starAngle θ r = ∑ i, (starPhaseCoeff r i:ℝ)*θ i := by
  induction r with
  | nil => simp [starAngle,starPhaseCoeff]
  | cons h r ih =>
    rcases h with ⟨j,k⟩
    have H (i : Fin 6) : starPhaseCoeff ((j,k)::r) i =
        (if j=i then k else 0)+starPhaseCoeff r i := by
      by_cases e : j=i <;> simp [starPhaseCoeff,e]
    rw [starAngle,ih]
    simp_rw [H,Int.cast_add,add_mul,Finset.sum_add_distrib]
    simp [Int.cast_ite,ite_mul,Finset.sum_ite_eq',eq_comm]

def starPhaseNorm (r : List (Fin 6 × ℤ)) : List (Fin 6 × ℤ) :=
  [(0,starPhaseCoeff r 0),(1,starPhaseCoeff r 1),(2,starPhaseCoeff r 2),
    (3,starPhaseCoeff r 3),(4,starPhaseCoeff r 4),(5,starPhaseCoeff r 5)]

lemma starPhaseNorm_coeff (r : List (Fin 6 × ℤ)) (i : Fin 6) :
    starPhaseCoeff (starPhaseNorm r) i=starPhaseCoeff r i := by
  fin_cases i <;> simp [starPhaseCoeff,starPhaseNorm]

lemma starAngle_norm (θ : Fin 6 → ℝ) (r : List (Fin 6 × ℤ)) :
    starAngle θ (starPhaseNorm r)=starAngle θ r := by
  rw [starAngle_coeff_sum,starAngle_coeff_sum]
  simp only [starPhaseNorm_coeff]

lemma starAngle_append (θ : Fin 6 → ℝ) (l r : List (Fin 6 × ℤ)) :
    starAngle θ (l++r)=starAngle θ l+starAngle θ r := by
  induction l with
  | nil => simp [starAngle]
  | cons h l ih =>
    rcases h with ⟨i,j⟩
    simp [starAngle,ih,add_assoc]

structure StarRawKey where
  scalar : List (Fin 16)
  angle : List (Fin 6 × ℤ)
  deriving DecidableEq

def starRawKeyCompare (a b : StarRawKey) : Ordering :=
  match compare a.scalar b.scalar with
  | .eq => compare (a.angle.map Prod.snd) (b.angle.map Prod.snd)
  | o => o

structure StarRawTerm where
  coeff : ℤ
  key : StarRawKey
  deriving DecidableEq

def starRawNorm (t : StarRawTerm) : StarRawTerm :=
  ⟨t.coeff,⟨t.key.scalar.mergeSort (fun a b => decide (a ≤ b)),starPhaseNorm t.key.angle⟩⟩

noncomputable def starRawEval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (t : StarRawTerm) : ℂ :=
  (t.coeff:ℂ)*((starProd v t.key.scalar:ℝ):ℂ)*phase (starAngle θ t.key.angle)

lemma starRawNorm_eval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (t : StarRawTerm) :
    starRawEval v θ (starRawNorm t)=starRawEval v θ t := by
  unfold starRawEval starRawNorm
  dsimp only
  rw [starProd_perm v (List.mergeSort_perm _ _),starAngle_norm]

def starRawMul (p q : StarRawTerm) : StarRawTerm :=
  ⟨p.coeff*q.coeff,⟨p.key.scalar++q.key.scalar,p.key.angle++q.key.angle⟩⟩

lemma starRawMul_eval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (p q : StarRawTerm) :
    starRawEval v θ (starRawMul p q)=starRawEval v θ p*starRawEval v θ q := by
  unfold starRawEval starRawMul
  dsimp only
  rw [starProd_append,starAngle_append,phase_add]
  push_cast
  ring

end Astra2.BenzenoidFourAdjacent

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

noncomputable def starRawSum (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) : List StarRawTerm → ℂ
  | [] => 0
  | a::r => starRawEval v θ a + starRawSum v θ r

lemma starRawSum_append (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (l r : List StarRawTerm) :
    starRawSum v θ (l++r)=starRawSum v θ l+starRawSum v θ r := by
  induction l with
  | nil => simp [starRawSum]
  | cons a l ih => simp [starRawSum,ih,add_assoc]

lemma starRawSum_perm (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) {l r : List StarRawTerm}
    (h : l.Perm r) : starRawSum v θ l=starRawSum v θ r := by
  induction h with
  | nil => rfl
  | cons i h ih => simp [starRawSum,ih]
  | swap i j l => simp [starRawSum]; ring
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

def starRawPolyMul (p q : List StarRawTerm) : List StarRawTerm :=
  p.flatMap fun a => q.map (starRawMul a)

lemma starRawSum_map_mul (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ)
    (a : StarRawTerm) (q : List StarRawTerm) :
    starRawSum v θ (q.map (starRawMul a))=starRawEval v θ a*starRawSum v θ q := by
  induction q with
  | nil => simp [starRawSum]
  | cons b q ih =>
    simp [starRawSum,starRawMul_eval,ih,mul_add]

lemma starRawPolyMul_eval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ)
    (p q : List StarRawTerm) :
    starRawSum v θ (starRawPolyMul p q)=starRawSum v θ p*starRawSum v θ q := by
  induction p with
  | nil => simp [starRawPolyMul,starRawSum]
  | cons a p ih =>
    change starRawSum v θ (q.map (starRawMul a) ++ starRawPolyMul p q) = _
    rw [starRawSum_append,starRawSum_map_mul,ih,starRawSum,add_mul]

lemma starRawSum_map_norm (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (p : List StarRawTerm) :
    starRawSum v θ (p.map starRawNorm)=starRawSum v θ p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [starRawSum,starRawNorm_eval,ih]

/- Add adjacent equal normalized keys, after exact finite sorting. -/
def starRawCollect : List StarRawTerm → List StarRawTerm
  | [] => []
  | a::r =>
    match starRawCollect r with
    | [] => [a]
    | b::q =>
      if a.key=b.key then ⟨a.coeff+b.coeff,a.key⟩::q else a::b::q

lemma starRawEval_join (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (a b : StarRawTerm)
    (h : a.key=b.key) :
    starRawEval v θ ⟨a.coeff+b.coeff,a.key⟩=starRawEval v θ a+starRawEval v θ b := by
  unfold starRawEval
  dsimp only
  rw [←h]
  push_cast
  ring

lemma starRawCollect_eval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (p : List StarRawTerm) :
    starRawSum v θ (starRawCollect p)=starRawSum v θ p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [starRawSum,←ih]
    simp only [starRawCollect]
    cases hp : starRawCollect p with
    | nil => simp [starRawSum]
    | cons b q =>
      by_cases h : a.key=b.key
      · simp only [if_pos h,starRawSum]
        rw [starRawEval_join v θ a b h,add_assoc]
      · simp [h,starRawSum]

lemma starRawSum_filter_nonzero (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (p : List StarRawTerm) :
    starRawSum v θ (p.filter fun a => a.coeff≠0)=starRawSum v θ p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have I : starRawSum v θ (p.filter fun a => !decide (a.coeff=0))=starRawSum v θ p := by
      simpa only [decide_not] using ih
    by_cases h : a.coeff=0
    · simp [h,starRawSum,I,starRawEval]
    · simp [h,starRawSum,I]

def starRawNormalize (p : List StarRawTerm) : List StarRawTerm :=
  (starRawCollect ((p.map starRawNorm).mergeSort fun a b => starRawKeyCompare a.key b.key != .gt)).filter
    (fun a => a.coeff≠0)

/- Verified normalization of actual polynomial certificates; it is a
real algebraic theorem and the finite equality is checked separately
by kernel reduction. -/
theorem starRawNormalize_eval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (p : List StarRawTerm) :
    starRawSum v θ (starRawNormalize p)=starRawSum v θ p := by
  unfold starRawNormalize
  rw [starRawSum_filter_nonzero,starRawCollect_eval,
    starRawSum_perm v θ (List.mergeSort_perm _ _),starRawSum_map_norm]

end Astra2.BenzenoidFourAdjacent

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

noncomputable def starRawGap (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (p : List StarRawTerm) : ℂ :=
  starRawSum v 0 p-starRawSum v θ p

lemma starRawGap_append (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (p q : List StarRawTerm) :
    starRawGap v θ (p++q)=starRawGap v θ p+starRawGap v θ q := by
  unfold starRawGap
  rw [starRawSum_append,starRawSum_append]
  ring

lemma starRawGap_norm (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (p : List StarRawTerm) :
    starRawGap v θ (starRawNormalize p)=starRawGap v θ p := by
  unfold starRawGap
  rw [starRawNormalize_eval,starRawNormalize_eval]

def starRawNonconstant (t : StarRawTerm) : Prop :=
  ∃ i : Fin 6, starPhaseCoeff t.key.angle i ≠ 0

instance starRawNonconstant_decidable (t : StarRawTerm) : Decidable (starRawNonconstant t) := by
  unfold starRawNonconstant
  infer_instance

def starRawNonconstantTerms (p : List StarRawTerm) : List StarRawTerm :=
  p.filter fun t => decide (starRawNonconstant t)

lemma starRawEval_constant (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (t : StarRawTerm)
    (h : ¬starRawNonconstant t) : starRawEval v 0 t=starRawEval v θ t := by
  have H (i : Fin 6) : starPhaseCoeff t.key.angle i=0 := by
    by_contra hn
    exact h ⟨i,hn⟩
  have E (φ : Fin 6 → ℝ) : starAngle φ t.key.angle=0 := by
    rw [starAngle_coeff_sum]
    simp [H]
  unfold starRawEval
  rw [E 0,E θ]

/- Every phase-constant monomial cancels identically in the physical
alignment gap. Removing it is exact, including cancellations among the
signed angular exponents. -/
theorem starRawNonconstantTerms_gap (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (p : List StarRawTerm) :
    starRawGap v θ (starRawNonconstantTerms p)=starRawGap v θ p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    by_cases h : starRawNonconstant t
    · simp [starRawNonconstantTerms,h,starRawGap,starRawSum] at ih ⊢
      linear_combination ih
    · simp [starRawNonconstantTerms,h,starRawGap,starRawSum] at ih ⊢
      rw [starRawEval_constant v θ t h]
      linear_combination ih

def starRawNeg (p : List StarRawTerm) : List StarRawTerm :=
  p.map fun t => ⟨-t.coeff,t.key⟩

lemma starRawNeg_eval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (p : List StarRawTerm) :
    starRawSum v θ (starRawNeg p) = -starRawSum v θ p := by
  induction p with
  | nil => simp [starRawNeg,starRawSum]
  | cons t p ih =>
    change starRawSum v θ (⟨-t.coeff,t.key⟩::starRawNeg p) = _
    rw [starRawSum,ih,starRawSum]
    unfold starRawEval
    push_cast
    ring

end Astra2.BenzenoidFourAdjacent

namespace Astra2.BenzenoidFourAdjacent

/- Structurally recursive merge with explicit fuel, preserving every
term even if fuel is exhausted. This uses transparent kernel recursion
rather than the library's optimized well-founded sort. -/
def starMergeFuel {α : Type*} (cmp : α → α → Bool) : ℕ → List α → List α → List α
  | 0,l,r => l++r
  | _+1,[],r => r
  | _+1,l,[] => l
  | n+1,a::l,b::r =>
    if cmp a b then a::starMergeFuel cmp n l (b::r)
    else b::starMergeFuel cmp n (a::l) r

lemma starMergeFuel_perm {α : Type*} (cmp : α → α → Bool) (n : ℕ) (l r : List α) :
    (starMergeFuel cmp n l r).Perm (l++r) := by
  induction n generalizing l r with
  | zero => rfl
  | succ n ih =>
    cases l with
    | nil => simp [starMergeFuel]
    | cons a l =>
      cases r with
      | nil => simp [starMergeFuel]
      | cons b r =>
        by_cases h : cmp a b
        · simp only [starMergeFuel,h,if_pos,List.cons_append]
          exact (ih l (b::r)).cons a
        · simp only [starMergeFuel,h,if_neg,List.cons_append]
          exact ((ih (a::l) r).cons b).trans List.perm_middle.symm

def starSortFuel {α : Type*} (cmp : α → α → Bool) : ℕ → List α → List α
  | 0,l => l
  | n+1,l =>
    if l.length≤1 then l
    else starMergeFuel cmp l.length (starSortFuel cmp n (l.take (l.length/2)))
      (starSortFuel cmp n (l.drop (l.length/2)))

lemma starSortFuel_perm {α : Type*} (cmp : α → α → Bool) (n : ℕ) (l : List α) :
    (starSortFuel cmp n l).Perm l := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    by_cases h : l.length≤1
    · simp [starSortFuel,h]
    · rw [starSortFuel,if_neg h]
      exact (starMergeFuel_perm cmp _ _ _).trans (((ih _).append (ih _)).trans (by rw [List.take_append_drop]))

/- Transparent scalar word and signed-key sorting. The proof of
preserved evaluation requires permutation only, not a completeness
claim for unbounded list normalization. -/
def starRawTransparentNorm (t : StarRawTerm) : StarRawTerm :=
  ⟨t.coeff,⟨starSortFuel (fun a b=>decide (a≤b)) t.key.scalar.length t.key.scalar,
    starPhaseNorm t.key.angle⟩⟩

lemma starRawTransparentNorm_eval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (t : StarRawTerm) :
    starRawEval v θ (starRawTransparentNorm t)=starRawEval v θ t := by
  unfold starRawTransparentNorm starRawEval
  dsimp only
  rw [starProd_perm v (starSortFuel_perm _ _ _),starAngle_norm]

lemma starRawSum_map_transparentNorm (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ)
    (p : List StarRawTerm) :
    starRawSum v θ (p.map starRawTransparentNorm)=starRawSum v θ p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [starRawSum,starRawTransparentNorm_eval,ih]

def starRawTransparentNormalize (p : List StarRawTerm) : List StarRawTerm :=
  (starRawCollect (starSortFuel (fun a b=>starRawKeyCompare a.key b.key != .gt)
    p.length (p.map starRawTransparentNorm))).filter (fun a=>a.coeff≠0)

theorem starRawTransparentNormalize_eval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ)
    (p : List StarRawTerm) :
    starRawSum v θ (starRawTransparentNormalize p)=starRawSum v θ p := by
  unfold starRawTransparentNormalize
  rw [starRawSum_filter_nonzero,starRawCollect_eval,
    starRawSum_perm v θ (starSortFuel_perm _ _ _),starRawSum_map_transparentNorm]

end Astra2.BenzenoidFourAdjacent

namespace Astra2.BenzenoidFourAdjacent

/- Order phase keys before scalar words so the verified polynomial
coefficient output consists of physical signed phase groups. -/
def starPhaseFirstCompare (a b : StarRawKey) : Ordering :=
  match compare (a.angle.map Prod.snd) (b.angle.map Prod.snd) with
  | .eq => compare a.scalar b.scalar
  | o => o

def starRawPhaseFirstNormalize (p : List StarRawTerm) : List StarRawTerm :=
  (starRawCollect (starSortFuel (fun a b=>starPhaseFirstCompare a.key b.key != .gt)
    p.length (p.map starRawTransparentNorm))).filter (fun a=>a.coeff≠0)

theorem starRawPhaseFirstNormalize_eval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ)
    (p : List StarRawTerm) :
    starRawSum v θ (starRawPhaseFirstNormalize p)=starRawSum v θ p := by
  unfold starRawPhaseFirstNormalize
  rw [starRawSum_filter_nonzero,starRawCollect_eval,
    starRawSum_perm v θ (starSortFuel_perm _ _ _),starRawSum_map_transparentNorm]

def starRawPhaseFirstGapNormalize (p : List StarRawTerm) : List StarRawTerm :=
  starRawPhaseFirstNormalize (starRawNonconstantTerms p)

theorem starRawPhaseFirstGapNormalize_eval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ)
    (p : List StarRawTerm) :
    starRawGap v θ (starRawPhaseFirstGapNormalize p)=starRawGap v θ p := by
  unfold starRawPhaseFirstGapNormalize starRawGap
  rw [starRawPhaseFirstNormalize_eval,starRawPhaseFirstNormalize_eval]
  exact starRawNonconstantTerms_gap v θ p

/- One genuine signed Laurent phase and its integer scalar coefficients.
All terms in this group use exactly the given physical six-phase word. -/
structure StarPhaseGroup where
  angle : List (Fin 6 × ℤ)
  coeffs : List (ℤ × List (Fin 16))
  deriving DecidableEq

def starPhaseGroupExpand (g : StarPhaseGroup) : List StarRawTerm :=
  g.coeffs.map fun c=>⟨c.1,⟨c.2,g.angle⟩⟩

def starPhaseGroupsExpand (p : List StarPhaseGroup) : List StarRawTerm :=
  p.flatMap starPhaseGroupExpand

def starPhaseGroupKey (g : StarPhaseGroup) : List ℤ := g.angle.map Prod.snd

lemma starPhaseGroupsExpand_append (p q : List StarPhaseGroup) :
    starPhaseGroupsExpand (p++q)=starPhaseGroupsExpand p++starPhaseGroupsExpand q := by
  simp [starPhaseGroupsExpand,List.flatMap_append]

lemma starPhaseGroupsExpand_cons (g : StarPhaseGroup) (p : List StarPhaseGroup) :
    starPhaseGroupsExpand (g::p)=starPhaseGroupExpand g++starPhaseGroupsExpand p := rfl

end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

lemma starGroupAngle_zero (q : List (Fin 6 × ℤ)) : starAngle 0 q=0 := by
  rw [starAngle_coeff_sum]
  simp

lemma starGroupAngle_neg (θ : Fin 6 → ℝ) (q : List (Fin 6 × ℤ)) :
    starAngle θ (q.map (fun p=>(p.1,-p.2))) = -starAngle θ q := by
  induction q with
  | nil => simp [starAngle]
  | cons a q ih =>
    rcases a with ⟨i,k⟩
    simp [starAngle,ih,Int.cast_neg]
    ring

lemma starRawEval_re (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (t : StarRawTerm) :
    (starRawEval v θ t).re =
      (t.coeff:ℝ)*starProd v t.key.scalar*Real.cos (starAngle θ t.key.angle) := by
  unfold starRawEval
  simp [Complex.mul_re,Complex.mul_im,phase_re]

noncomputable def starGroupRealCoeff (v : Fin 16 → ℝ) (g : StarPhaseGroup) : ℝ :=
  (g.coeffs.map fun c=>(c.1:ℝ)*starProd v c.2).sum

/- Only the real determinant gap is needed by Hückel alignment.
Each signed phase group contributes its exact scalar coefficient
times 1-cos of its physical angle. -/
theorem starPhaseGroup_gap_re (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (g : StarPhaseGroup) :
    (starRawGap v θ (starPhaseGroupExpand g)).re =
      starGroupRealCoeff v g*rgap (starAngle θ g.angle) := by
  rcases g with ⟨q,r⟩
  induction r with
  | nil => simp [starPhaseGroupExpand,starRawGap,starRawSum,starGroupRealCoeff]
  | cons c r ih =>
    simp [starPhaseGroupExpand,starRawGap,starRawSum,Complex.sub_re,Complex.add_re,
      starRawEval_re,starGroupAngle_zero,starGroupRealCoeff,rgap] at ih ⊢
    linear_combination ih

def starNegPhaseWord (q : List (Fin 6 × ℤ)) : List (Fin 6 × ℤ) :=
  q.map fun p=>(p.1,-p.2)

/- Merge conjugate signed Laurent phases for real-gap evaluation.
The lexicographic representative is the one whose first nonzero
integer exponent is positive. Coefficients and scalar variables stay
exactly as in the actual determinant. -/
def starCanonicalGroup (g : StarPhaseGroup) : StarPhaseGroup :=
  if compare (g.angle.map Prod.snd) ((starNegPhaseWord g.angle).map Prod.snd)=.lt
    then ⟨starNegPhaseWord g.angle,g.coeffs⟩ else g

theorem starCanonicalGroup_gap_re (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (g : StarPhaseGroup) :
    (starRawGap v θ (starPhaseGroupExpand (starCanonicalGroup g))).re =
      (starRawGap v θ (starPhaseGroupExpand g)).re := by
  unfold starCanonicalGroup
  split
  · rw [starPhaseGroup_gap_re,starPhaseGroup_gap_re]
    simp [starGroupRealCoeff,starNegPhaseWord,starGroupAngle_neg,rgap_neg]
  · rfl

theorem starCanonicalGroups_gap_re (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (p : List StarPhaseGroup) :
    (starRawGap v θ (starPhaseGroupsExpand (p.map starCanonicalGroup))).re =
      (starRawGap v θ (starPhaseGroupsExpand p)).re := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [List.map_cons,starPhaseGroupsExpand_cons,starRawGap_append,Complex.add_re,
      starCanonicalGroup_gap_re,ih]

end Astra2.BenzenoidFourAdjacent



namespace Astra2.BenzenoidFourAdjacent


/- A single actual real angular row, with the factor two from its
conjugate Laurent pair retained in the integer coefficient. -/
def starRealTargetGroup (sgn : ℤ) (r : StarTermRow) : StarPhaseGroup :=
  ⟨starPhaseNorm r.2.2,[(2*sgn*(r.1:ℤ),r.2.1)]⟩

lemma starRealTargetGroup_gap (d : StarScalarData) (θ : Fin 6 → ℝ) (sgn : ℤ) (r : StarTermRow) :
    (starRawGap d.v θ (starPhaseGroupExpand (starRealTargetGroup sgn r))).re =
      2*(sgn:ℝ)*(r.1:ℝ)*starTerm d θ r.2.1 r.2.2 := by
  rw [starPhaseGroup_gap_re]
  simp [starRealTargetGroup,starGroupRealCoeff,starAngle_norm,starTerm]
  ring

lemma starRealTargetList_gap (d : StarScalarData) (θ : Fin 6 → ℝ) (sgn : ℤ) (r : List StarTermRow) :
    (starRawGap d.v θ (starPhaseGroupsExpand (r.map (starRealTargetGroup sgn)))).re =
      2*(sgn:ℝ)*starTermsSum d θ r := by
  induction r with
  | nil => simp [starPhaseGroupsExpand,starRawGap,starRawSum,starTermsSum]
  | cons a r ih =>
    rcases a with ⟨c,l,q⟩
    simp only [List.map_cons,starPhaseGroupsExpand_cons,starRawGap_append,Complex.add_re,
      starRealTargetGroup_gap,ih,starTermsSum]
    ring


end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent

/- At the final signed phase-group stage all exponent words are
already canonical. Sort only the actual scalar word and leave the
physical six-angle representation untouched. -/
def starRawScalarNorm (t : StarRawTerm) : StarRawTerm :=
  ⟨t.coeff,⟨starSortFuel (fun a b=>decide (a≤b)) t.key.scalar.length t.key.scalar,
    t.key.angle⟩⟩

lemma starRawScalarNorm_eval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (t : StarRawTerm) :
    starRawEval v θ (starRawScalarNorm t)=starRawEval v θ t := by
  unfold starRawScalarNorm starRawEval
  dsimp only
  rw [starProd_perm v (starSortFuel_perm _ _ _)]

lemma starRawSum_map_scalarNorm (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ)
    (p : List StarRawTerm) :
    starRawSum v θ (p.map starRawScalarNorm)=starRawSum v θ p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [starRawSum,starRawScalarNorm_eval,ih]

def starRawScalarNormalize (p : List StarRawTerm) : List StarRawTerm :=
  (starRawCollect (starSortFuel (fun a b=>starRawKeyCompare a.key b.key != .gt)
    p.length (p.map starRawScalarNorm))).filter (fun a=>a.coeff≠0)

theorem starRawScalarNormalize_eval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ)
    (p : List StarRawTerm) :
    starRawSum v θ (starRawScalarNormalize p)=starRawSum v θ p := by
  unfold starRawScalarNormalize
  rw [starRawSum_filter_nonzero,starRawCollect_eval,
    starRawSum_perm v θ (starSortFuel_perm _ _ _),starRawSum_map_scalarNorm]

lemma starRawScalarNormalize_gap (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ)
    (p : List StarRawTerm) :
    starRawGap v θ (starRawScalarNormalize p)=starRawGap v θ p := by
  unfold starRawGap
  rw [starRawScalarNormalize_eval,starRawScalarNormalize_eval]

end Astra2.BenzenoidFourAdjacent



namespace Astra2.BenzenoidFourAdjacent
noncomputable def starRadialAt (d : StarScalarData) (x : ℝ) (hx : 0≤x) : StarScalarData :=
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


end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent

/- All six rotations/reflections preserving the alternating physical
endpoint and middle sector types, with the original port 0 sent to j. -/
def starSymPort (j : Fin 6) : Equiv.Perm (Fin 6) where
  toFun i := if j.val % 2 = 0 then i+j else j-i
  invFun i := if j.val % 2 = 0 then i-j else j-i
  left_inv := by intro i; fin_cases j <;> fin_cases i <;> decide
  right_inv := by intro i; fin_cases j <;> fin_cases i <;> decide

lemma starSymPort_zero (j : Fin 6) : starSymPort j 0=j := by
  fin_cases j <;> decide

def starSymScalarMap : Fin 6 → Fin 16 → Fin 16 :=
  ![![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
    ![0,2,1,6,5,4,3,7,9,8,12,11,10,13,15,14],
    ![0,3,4,5,6,1,2,8,9,7,11,12,10,14,15,13],
    ![0,4,3,2,1,6,5,8,7,9,10,12,11,14,13,15],
    ![0,5,6,1,2,3,4,9,7,8,12,10,11,15,13,14],
    ![0,6,5,4,3,2,1,9,8,7,11,10,12,15,14,13]]

def starSymPhaseMap : Fin 6 → Fin 6 → Fin 6 :=
  ![![0,1,2,3,4,5],
    ![0,5,4,3,2,1],
    ![2,3,4,5,0,1],
    ![2,1,0,5,4,3],
    ![4,5,0,1,2,3],
    ![4,3,2,1,0,5]]

def starSymSign : Fin 6 → ℤ := ![1,-1,1,-1,1,-1]

noncomputable def starSymData (d : StarScalarData) (j : Fin 6) : StarScalarData := by
  refine ⟨fun i => d.v (starSymScalarMap j i), fun i => d.nonneg (starSymScalarMap j i),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals fin_cases j <;> first | exact d.hs0 | exact d.hs1 | exact d.hs2 | exact d.hm0 | exact d.hm1 | exact d.hm2

noncomputable def starSymTheta (θ : Fin 6 → ℝ) (j : Fin 6) : Fin 6 → ℝ :=
  fun i => (starSymSign j:ℝ)*θ (starSymPhaseMap j i)

end Astra2.BenzenoidFourAdjacent

namespace Astra2.BenzenoidFourAdjacent

/- Literal variable and signed phase renaming induced by the physical
port rotation/reflection. Integer coefficients are untouched. -/
def starSymTerm (j : Fin 6) (t : StarRawTerm) : StarRawTerm :=
  ⟨t.coeff,⟨t.key.scalar.map (starSymScalarMap j),
    t.key.angle.map (fun p => (starSymPhaseMap j p.1,starSymSign j*p.2))⟩⟩

lemma starSymProd (d : StarScalarData) (j : Fin 6) (l : List (Fin 16)) :
    starProd d.v (l.map (starSymScalarMap j))=starProd (starSymData d j).v l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons,starProd,ih,starSymData]

lemma starSymAngle (θ : Fin 6 → ℝ) (j : Fin 6) (l : List (Fin 6 × ℤ)) :
    starAngle θ (l.map (fun p => (starSymPhaseMap j p.1,starSymSign j*p.2))) =
      starAngle (starSymTheta θ j) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨i,k⟩
    simp only [List.map_cons,starAngle,ih,starSymTheta,Int.cast_mul]
    ring

lemma starSymTerm_eval (d : StarScalarData) (θ : Fin 6 → ℝ) (j : Fin 6) (t : StarRawTerm) :
    starRawEval d.v θ (starSymTerm j t) =
      starRawEval (starSymData d j).v (starSymTheta θ j) t := by
  unfold starSymTerm starRawEval
  dsimp only
  rw [starSymProd,starSymAngle]

lemma starSymPoly_eval (d : StarScalarData) (θ : Fin 6 → ℝ) (j : Fin 6) (p : List StarRawTerm) :
    starRawSum d.v θ (p.map (starSymTerm j)) =
      starRawSum (starSymData d j).v (starSymTheta θ j) p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [starRawSum,starSymTerm_eval,ih]

lemma starSymTheta_zero (j : Fin 6) : starSymTheta 0 j=0 := by
  funext i
  simp [starSymTheta]

theorem starSymPoly_gap (d : StarScalarData) (θ : Fin 6 → ℝ) (j : Fin 6) (p : List StarRawTerm) :
    starRawGap d.v θ (p.map (starSymTerm j)) =
      starRawGap (starSymData d j).v (starSymTheta θ j) p := by
  unfold starRawGap
  rw [starSymPoly_eval d 0,starSymPoly_eval d θ,starSymTheta_zero]

end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Polynomial
open scoped BigOperators
def starWheelOnePhaseGroup (r : StarRawTerm) : StarPhaseGroup :=
  ⟨starPhaseNorm r.key.angle,[(r.coeff,r.key.scalar)]⟩
def starWheelCanonicalGroups (p : List StarRawTerm) : List StarPhaseGroup :=
  (p.map starWheelOnePhaseGroup).map starCanonicalGroup
lemma starWheelOnePhaseGroup_gap (v : Fin 16→ℝ) (θ : Fin 6→ℝ) (r : StarRawTerm) :
    starRawGap v θ (starPhaseGroupExpand (starWheelOnePhaseGroup r))=starRawGap v θ [r] := by
  rcases r with ⟨c,w,q⟩
  simp [starWheelOnePhaseGroup,starPhaseGroupExpand,starRawGap,starRawSum,starRawEval,starAngle_norm]
lemma starWheelPhaseGroups_gap (v : Fin 16→ℝ) (θ : Fin 6→ℝ) (p : List StarRawTerm) :
    starRawGap v θ (starPhaseGroupsExpand (p.map starWheelOnePhaseGroup))=starRawGap v θ p := by
  induction p with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons,starPhaseGroupsExpand_cons,starRawGap_append,starWheelOnePhaseGroup_gap,ih]
    rw [←starRawGap_append]
    rfl
lemma starWheelCanonicalGroups_gap_re (v : Fin 16→ℝ) (θ : Fin 6→ℝ) (p : List StarRawTerm) :
    (starRawGap v θ (starPhaseGroupsExpand (starWheelCanonicalGroups p))).re =
      (starRawGap v θ p).re := by
  unfold starWheelCanonicalGroups
  rw [starCanonicalGroups_gap_re,starWheelPhaseGroups_gap]
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
theorem starWheelCanonical_eq_of_normalized (v : Fin 16→ℝ) (θ : Fin 6→ℝ)
    (p q : List StarRawTerm)
    (h : starRawScalarNormalize (starPhaseGroupsExpand (starWheelCanonicalGroups p)) = q) :
    (starRawGap v θ p).re=(starRawGap v θ q).re := by
  calc
    _ = (starRawGap v θ (starPhaseGroupsExpand (starWheelCanonicalGroups p))).re :=
      (starWheelCanonicalGroups_gap_re v θ p).symm
    _ = (starRawGap v θ (starRawScalarNormalize (starPhaseGroupsExpand (starWheelCanonicalGroups p)))).re :=
      congrArg Complex.re (starRawScalarNormalize_gap v θ _).symm
    _ = _ := by rw [h]
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent
noncomputable def starWheelSignedPhaseTerm (c a : ℝ) : ℂ := (c:ℂ)*(1-phase a)
lemma starWheelSignedGroup_gap (v : Fin 16→ℝ) (θ : Fin 6→ℝ) (g : StarPhaseGroup) :
    starRawGap v θ (starPhaseGroupExpand g) =
      starWheelSignedPhaseTerm (starGroupRealCoeff v g) (starAngle θ g.angle) := by
  rcases g with ⟨q,r⟩
  induction r with
  | nil => simp [starRawGap,starRawSum,starPhaseGroupExpand,starGroupRealCoeff,starWheelSignedPhaseTerm]
  | cons a r ih =>
    simp [starRawGap,starRawSum,starPhaseGroupExpand,starRawEval,starGroupRealCoeff,
      starWheelSignedPhaseTerm,starGroupAngle_zero,phase_zero] at ih ⊢
    push_cast
    linear_combination ih
lemma starWheelTransparentNormalize_gap (v : Fin 16→ℝ) (θ : Fin 6→ℝ) (p : List StarRawTerm) :
    starRawGap v θ (starRawTransparentNormalize p)=starRawGap v θ p := by
  unfold starRawGap
  rw [starRawTransparentNormalize_eval,starRawTransparentNormalize_eval]
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open scoped BigOperators
def starWheelBucket (N : ℕ) (r : StarRawTerm) : Fin (N+1) :=
  ⟨((r.key.scalar.map Fin.val).sum +
      (r.key.angle.map fun p=>(p.2+2).toNat*(p.1.val+1)).sum) % (N+1),
    Nat.mod_lt _ (Nat.succ_pos _)⟩
def starWheelBucketRows (N : ℕ) (i : Fin (N+1)) (p : List StarRawTerm) : List StarRawTerm :=
  p.filter fun r=>starWheelBucket N r=i
lemma starWheelBucketRows_cons_gap (v : Fin 16→ℝ) (θ : Fin 6→ℝ) (N : ℕ)
    (i : Fin (N+1)) (a : StarRawTerm) (p : List StarRawTerm) :
    starRawGap v θ (starWheelBucketRows N i (a::p)) =
      (if starWheelBucket N a=i then starRawGap v θ [a] else 0)+
        starRawGap v θ (starWheelBucketRows N i p) := by
  by_cases h : starWheelBucket N a=i
  · have E : starWheelBucketRows N i (a::p)=a::starWheelBucketRows N i p := by simp [starWheelBucketRows,h]
    rw [E,if_pos h,←starRawGap_append v θ [a] (starWheelBucketRows N i p)]
    rfl
  · simp [starWheelBucketRows,h]
theorem starWheelGap_bucket_sum (v : Fin 16→ℝ) (θ : Fin 6→ℝ) (N : ℕ) (p : List StarRawTerm) :
    starRawGap v θ p=∑ i : Fin (N+1),starRawGap v θ (starWheelBucketRows N i p) := by
  induction p with
  | nil => simp [starWheelBucketRows,starRawGap,starRawSum]
  | cons a p ih =>
    change starRawGap v θ ([a]++p)=_
    rw [starRawGap_append,ih]
    simp_rw [starWheelBucketRows_cons_gap,Finset.sum_add_distrib]
    simp
theorem starWheelGap_bucket_eq (v : Fin 16→ℝ) (θ : Fin 6→ℝ) (N : ℕ)
    (p q : List StarRawTerm)
    (h : ∀ i : Fin (N+1),starRawScalarNormalize (starWheelBucketRows N i p) =
      starRawScalarNormalize (starWheelBucketRows N i q)) :
    starRawGap v θ p=starRawGap v θ q := by
  rw [starWheelGap_bucket_sum v θ N p,starWheelGap_bucket_sum v θ N q]
  apply Finset.sum_congr rfl
  intro i _
  rw [←starRawScalarNormalize_gap v θ (starWheelBucketRows N i p),h i,starRawScalarNormalize_gap]
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open scoped BigOperators
lemma starRawGap_nil (v : Fin 16→ℝ) (θ : Fin 6→ℝ) : starRawGap v θ []=0 := by
  simp [starRawGap,starRawSum]
lemma starRawGap_finconcat (v : Fin 16→ℝ) (θ : Fin 6→ℝ)
    {n : ℕ} (f : Fin n→List StarRawTerm) :
    starRawGap v θ (List.ofFn f).flatten=∑ i,starRawGap v θ (f i) := by
  induction n with
  | zero => simp [starRawGap_nil]
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons,starRawGap_append,Fin.sum_univ_succ,ih]
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
lemma star_charge_001 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  ((4:ℝ)/3)*(starTerm d θ [0,0,0,0,0,0,9,10,11,12] [(3,1),(4,1),(5,1)]) ≤ (((4:ℝ)/3)*(starTerm d θ [0,0,0,0,0,0,10,11,12] [(5,1)])+((8:ℝ)/3)*(starTerm d θ [0,0,0,0,0,0,9,10,11] [(3,1),(4,1)])) := by
  have E : starAngle θ [(3,1),(4,1),(5,1)] = (starAngle θ [(5,1)] + starAngle θ [(3,1),(4,1)]) := by
    simp [starAngle] <;> ring
  have H := star_gap_two (1:ℝ) (1:ℝ) (starAngle θ [(5,1)]) (starAngle θ [(3,1),(4,1)]) (by norm_num) (by norm_num)
  rw [←E] at H
  try simp only [rgap_neg] at H
  norm_num at H
  have B := mul_le_mul_of_nonneg_left H (starProd_nonneg d [0,0,0,0,0,0,9,10,11,12])
  have D0 := starProduct_drop d [0,0,0,0,0,0,9,10,11,12] [0,0,0,0,0,0,10,11,12] [9] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C0 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,9,10,11,12]) (starProd d.v [0,0,0,0,0,0,10,11,12]) ((1:ℝ)/2) (2:ℝ) (starAngle θ [(5,1)])
    (starProd_nonneg d [0,0,0,0,0,0,9,10,11,12]) (starProd_nonneg d [0,0,0,0,0,0,10,11,12]) (by norm_num) (by norm_num) D0
  have D1 := starProduct_drop d [0,0,0,0,0,0,9,10,11,12] [0,0,0,0,0,0,9,10,11] [12] (1:ℝ)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C1 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,9,10,11,12]) (starProd d.v [0,0,0,0,0,0,9,10,11]) (1:ℝ) (2:ℝ) (starAngle θ [(3,1),(4,1)])
    (starProd_nonneg d [0,0,0,0,0,0,9,10,11,12]) (starProd_nonneg d [0,0,0,0,0,0,9,10,11]) (by norm_num) (by norm_num) D1
  unfold starTerm
  nlinarith only [B,C0,C1]


lemma star_charge_002 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  ((2:ℝ)/3)*(starTerm d θ [0,0,0,0,0,0,9,10,11,12] [(3,1),(4,1),(5,1)]) ≤ ((1:ℝ)*(starTerm d θ [0,0,0,0,0,0,10,11,12] [(1,1)])+(1:ℝ)*(starTerm d θ [0,0,0,0,0,0,9,10,11,12] [(1,1),(3,1),(4,1),(5,1)])) := by
  have E : starAngle θ [(3,1),(4,1),(5,1)] = ((-(starAngle θ [(1,1)])) + starAngle θ [(1,1),(3,1),(4,1),(5,1)]) := by
    simp [starAngle] <;> ring
  have H := star_gap_two (1:ℝ) (2:ℝ) ((-(starAngle θ [(1,1)]))) (starAngle θ [(1,1),(3,1),(4,1),(5,1)]) (by norm_num) (by norm_num)
  rw [←E] at H
  try simp only [rgap_neg] at H
  norm_num at H
  have B := mul_le_mul_of_nonneg_left H (starProd_nonneg d [0,0,0,0,0,0,9,10,11,12])
  have D0 := starProduct_drop d [0,0,0,0,0,0,9,10,11,12] [0,0,0,0,0,0,10,11,12] [9] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C0 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,9,10,11,12]) (starProd d.v [0,0,0,0,0,0,10,11,12]) ((1:ℝ)/2) (3:ℝ) (starAngle θ [(1,1)])
    (starProd_nonneg d [0,0,0,0,0,0,9,10,11,12]) (starProd_nonneg d [0,0,0,0,0,0,10,11,12]) (by norm_num) (by norm_num) D0
  have D1 := starProduct_drop d [0,0,0,0,0,0,9,10,11,12] [0,0,0,0,0,0,9,10,11,12] [] (1:ℝ)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C1 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,9,10,11,12]) (starProd d.v [0,0,0,0,0,0,9,10,11,12]) (1:ℝ) ((3:ℝ)/2) (starAngle θ [(1,1),(3,1),(4,1),(5,1)])
    (starProd_nonneg d [0,0,0,0,0,0,9,10,11,12]) (starProd_nonneg d [0,0,0,0,0,0,9,10,11,12]) (by norm_num) (by norm_num) D1
  unfold starTerm
  nlinarith only [B,C0,C1]


lemma star_charge_003 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  ((1:ℝ)/3)*(starTerm d θ [0,0,0,0,0,0,3,9,11,12] [(3,1),(4,1),(5,1)]) ≤ (((2:ℝ)/3)*(starTerm d θ [0,0,0,0,0,0,3,11,12] [(5,1)])+((4:ℝ)/9)*(starTerm d θ [0,0,0,0,0,0,3,9,11] [(3,1),(4,1)])) := by
  have E : starAngle θ [(3,1),(4,1),(5,1)] = (starAngle θ [(5,1)] + starAngle θ [(3,1),(4,1)]) := by
    simp [starAngle] <;> ring
  have H := star_gap_two (1:ℝ) (3:ℝ) (starAngle θ [(5,1)]) (starAngle θ [(3,1),(4,1)]) (by norm_num) (by norm_num)
  rw [←E] at H
  try simp only [rgap_neg] at H
  norm_num at H
  have B := mul_le_mul_of_nonneg_left H (starProd_nonneg d [0,0,0,0,0,0,3,9,11,12])
  have D0 := starProduct_drop d [0,0,0,0,0,0,3,9,11,12] [0,0,0,0,0,0,3,11,12] [9] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C0 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,3,9,11,12]) (starProd d.v [0,0,0,0,0,0,3,11,12]) ((1:ℝ)/2) (4:ℝ) (starAngle θ [(5,1)])
    (starProd_nonneg d [0,0,0,0,0,0,3,9,11,12]) (starProd_nonneg d [0,0,0,0,0,0,3,11,12]) (by norm_num) (by norm_num) D0
  have D1 := starProduct_drop d [0,0,0,0,0,0,3,9,11,12] [0,0,0,0,0,0,3,9,11] [12] (1:ℝ)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C1 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,3,9,11,12]) (starProd d.v [0,0,0,0,0,0,3,9,11]) (1:ℝ) ((4:ℝ)/3) (starAngle θ [(3,1),(4,1)])
    (starProd_nonneg d [0,0,0,0,0,0,3,9,11,12]) (starProd_nonneg d [0,0,0,0,0,0,3,9,11]) (by norm_num) (by norm_num) D1
  unfold starTerm
  nlinarith only [B,C0,C1]


lemma star_charge_004 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  ((1:ℝ)/3)*(starTerm d θ [0,0,0,0,0,0,3,9,11,12] [(3,1),(4,1),(5,1)]) ≤ ((1:ℝ)*(starTerm d θ [0,0,0,0,0,0,3,9,12] [(4,1),(5,1)])+((1:ℝ)/4)*(starTerm d θ [0,0,0,0,0,0,3,11,12] [(3,1)])) := by
  have E : starAngle θ [(3,1),(4,1),(5,1)] = (starAngle θ [(4,1),(5,1)] + starAngle θ [(3,1)]) := by
    simp [starAngle] <;> ring
  have H := star_gap_two (1:ℝ) (2:ℝ) (starAngle θ [(4,1),(5,1)]) (starAngle θ [(3,1)]) (by norm_num) (by norm_num)
  rw [←E] at H
  try simp only [rgap_neg] at H
  norm_num at H
  have B := mul_le_mul_of_nonneg_left H (starProd_nonneg d [0,0,0,0,0,0,3,9,11,12])
  have D0 := starProduct_drop d [0,0,0,0,0,0,3,9,11,12] [0,0,0,0,0,0,3,9,12] [11] (1:ℝ)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C0 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,3,9,11,12]) (starProd d.v [0,0,0,0,0,0,3,9,12]) (1:ℝ) (3:ℝ) (starAngle θ [(4,1),(5,1)])
    (starProd_nonneg d [0,0,0,0,0,0,3,9,11,12]) (starProd_nonneg d [0,0,0,0,0,0,3,9,12]) (by norm_num) (by norm_num) D0
  have D1 := starProduct_drop d [0,0,0,0,0,0,3,9,11,12] [0,0,0,0,0,0,3,11,12] [9] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C1 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,3,9,11,12]) (starProd d.v [0,0,0,0,0,0,3,11,12]) ((1:ℝ)/2) ((3:ℝ)/2) (starAngle θ [(3,1)])
    (starProd_nonneg d [0,0,0,0,0,0,3,9,11,12]) (starProd_nonneg d [0,0,0,0,0,0,3,11,12]) (by norm_num) (by norm_num) D1
  unfold starTerm
  nlinarith only [B,C0,C1]


lemma star_charge_005 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  ((1:ℝ)/3)*(starTerm d θ [0,0,0,0,0,0,3,9,11,12] [(3,1),(4,1),(5,1)]) ≤ ((1:ℝ)*(starTerm d θ [0,0,0,0,0,0,3,9,11,12] [(4,1),(5,1)])+((1:ℝ)/4)*(starTerm d θ [0,0,0,0,0,0,3,11,12] [(3,1)])) := by
  have E : starAngle θ [(3,1),(4,1),(5,1)] = (starAngle θ [(4,1),(5,1)] + starAngle θ [(3,1)]) := by
    simp [starAngle] <;> ring
  have H := star_gap_two (1:ℝ) (2:ℝ) (starAngle θ [(4,1),(5,1)]) (starAngle θ [(3,1)]) (by norm_num) (by norm_num)
  rw [←E] at H
  try simp only [rgap_neg] at H
  norm_num at H
  have B := mul_le_mul_of_nonneg_left H (starProd_nonneg d [0,0,0,0,0,0,3,9,11,12])
  have D0 := starProduct_drop d [0,0,0,0,0,0,3,9,11,12] [0,0,0,0,0,0,3,9,11,12] [] (1:ℝ)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C0 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,3,9,11,12]) (starProd d.v [0,0,0,0,0,0,3,9,11,12]) (1:ℝ) (3:ℝ) (starAngle θ [(4,1),(5,1)])
    (starProd_nonneg d [0,0,0,0,0,0,3,9,11,12]) (starProd_nonneg d [0,0,0,0,0,0,3,9,11,12]) (by norm_num) (by norm_num) D0
  have D1 := starProduct_drop d [0,0,0,0,0,0,3,9,11,12] [0,0,0,0,0,0,3,11,12] [9] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C1 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,3,9,11,12]) (starProd d.v [0,0,0,0,0,0,3,11,12]) ((1:ℝ)/2) ((3:ℝ)/2) (starAngle θ [(3,1)])
    (starProd_nonneg d [0,0,0,0,0,0,3,9,11,12]) (starProd_nonneg d [0,0,0,0,0,0,3,11,12]) (by norm_num) (by norm_num) D1
  unfold starTerm
  nlinarith only [B,C0,C1]


lemma star_charge_006 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  (1:ℝ)*(starTerm d θ [0,0,0,0,0,0,2,9,11,12] [(3,1),(4,1),(5,1)]) ≤ ((2:ℝ)*(starTerm d θ [0,0,0,0,0,0,2,9,11] [(4,1)])+(1:ℝ)*(starTerm d θ [0,0,0,0,0,0,2,11,12] [(3,1),(5,1)])) := by
  have E : starAngle θ [(3,1),(4,1),(5,1)] = (starAngle θ [(4,1)] + starAngle θ [(3,1),(5,1)]) := by
    simp [starAngle] <;> ring
  have H := star_gap_two (1:ℝ) (1:ℝ) (starAngle θ [(4,1)]) (starAngle θ [(3,1),(5,1)]) (by norm_num) (by norm_num)
  rw [←E] at H
  try simp only [rgap_neg] at H
  norm_num at H
  have B := mul_le_mul_of_nonneg_left H (starProd_nonneg d [0,0,0,0,0,0,2,9,11,12])
  have D0 := starProduct_drop d [0,0,0,0,0,0,2,9,11,12] [0,0,0,0,0,0,2,9,11] [12] (1:ℝ)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C0 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,2,9,11,12]) (starProd d.v [0,0,0,0,0,0,2,9,11]) (1:ℝ) (2:ℝ) (starAngle θ [(4,1)])
    (starProd_nonneg d [0,0,0,0,0,0,2,9,11,12]) (starProd_nonneg d [0,0,0,0,0,0,2,9,11]) (by norm_num) (by norm_num) D0
  have D1 := starProduct_drop d [0,0,0,0,0,0,2,9,11,12] [0,0,0,0,0,0,2,11,12] [9] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C1 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,2,9,11,12]) (starProd d.v [0,0,0,0,0,0,2,11,12]) ((1:ℝ)/2) (2:ℝ) (starAngle θ [(3,1),(5,1)])
    (starProd_nonneg d [0,0,0,0,0,0,2,9,11,12]) (starProd_nonneg d [0,0,0,0,0,0,2,11,12]) (by norm_num) (by norm_num) D1
  unfold starTerm
  nlinarith only [B,C0,C1]


lemma star_charge_014 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  ((1:ℝ)/2)*(starTerm d θ [0,0,0,0,0,0,8,9,11,12] [(2,1),(3,1),(4,1),(5,1)]) ≤ (((1:ℝ)/2)*(starTerm d θ [0,0,0,0,0,0,9,11,12] [(4,1)])+((1:ℝ)/2)*(starTerm d θ [0,0,0,0,0,0,8,11,12] [(2,1),(3,1),(5,1)])) := by
  have E : starAngle θ [(2,1),(3,1),(4,1),(5,1)] = (starAngle θ [(4,1)] + starAngle θ [(2,1),(3,1),(5,1)]) := by
    simp [starAngle] <;> ring
  have H := star_gap_two (1:ℝ) (1:ℝ) (starAngle θ [(4,1)]) (starAngle θ [(2,1),(3,1),(5,1)]) (by norm_num) (by norm_num)
  rw [←E] at H
  try simp only [rgap_neg] at H
  norm_num at H
  have B := mul_le_mul_of_nonneg_left H (starProd_nonneg d [0,0,0,0,0,0,8,9,11,12])
  have D0 := starProduct_drop d [0,0,0,0,0,0,8,9,11,12] [0,0,0,0,0,0,9,11,12] [8] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C0 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,8,9,11,12]) (starProd d.v [0,0,0,0,0,0,9,11,12]) ((1:ℝ)/2) (2:ℝ) (starAngle θ [(4,1)])
    (starProd_nonneg d [0,0,0,0,0,0,8,9,11,12]) (starProd_nonneg d [0,0,0,0,0,0,9,11,12]) (by norm_num) (by norm_num) D0
  have D1 := starProduct_drop d [0,0,0,0,0,0,8,9,11,12] [0,0,0,0,0,0,8,11,12] [9] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C1 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,8,9,11,12]) (starProd d.v [0,0,0,0,0,0,8,11,12]) ((1:ℝ)/2) (2:ℝ) (starAngle θ [(2,1),(3,1),(5,1)])
    (starProd_nonneg d [0,0,0,0,0,0,8,9,11,12]) (starProd_nonneg d [0,0,0,0,0,0,8,11,12]) (by norm_num) (by norm_num) D1
  unfold starTerm
  nlinarith only [B,C0,C1]


lemma star_charge_015 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  ((1:ℝ)/2)*(starTerm d θ [0,0,0,0,0,0,8,9,11,12] [(2,1),(3,1),(4,1),(5,1)]) ≤ ((1:ℝ)*(starTerm d θ [0,0,0,0,0,0,9,11,12] [(3,1),(4,1)])+((1:ℝ)/3)*(starTerm d θ [0,0,0,0,0,0,8,11,12] [(2,1),(5,1)])) := by
  have E : starAngle θ [(2,1),(3,1),(4,1),(5,1)] = (starAngle θ [(3,1),(4,1)] + starAngle θ [(2,1),(5,1)]) := by
    simp [starAngle] <;> ring
  have H := star_gap_two (1:ℝ) (3:ℝ) (starAngle θ [(3,1),(4,1)]) (starAngle θ [(2,1),(5,1)]) (by norm_num) (by norm_num)
  rw [←E] at H
  try simp only [rgap_neg] at H
  norm_num at H
  have B := mul_le_mul_of_nonneg_left H (starProd_nonneg d [0,0,0,0,0,0,8,9,11,12])
  have D0 := starProduct_drop d [0,0,0,0,0,0,8,9,11,12] [0,0,0,0,0,0,9,11,12] [8] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C0 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,8,9,11,12]) (starProd d.v [0,0,0,0,0,0,9,11,12]) ((1:ℝ)/2) (4:ℝ) (starAngle θ [(3,1),(4,1)])
    (starProd_nonneg d [0,0,0,0,0,0,8,9,11,12]) (starProd_nonneg d [0,0,0,0,0,0,9,11,12]) (by norm_num) (by norm_num) D0
  have D1 := starProduct_drop d [0,0,0,0,0,0,8,9,11,12] [0,0,0,0,0,0,8,11,12] [9] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C1 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,8,9,11,12]) (starProd d.v [0,0,0,0,0,0,8,11,12]) ((1:ℝ)/2) ((4:ℝ)/3) (starAngle θ [(2,1),(5,1)])
    (starProd_nonneg d [0,0,0,0,0,0,8,9,11,12]) (starProd_nonneg d [0,0,0,0,0,0,8,11,12]) (by norm_num) (by norm_num) D1
  unfold starTerm
  nlinarith only [B,C0,C1]


lemma star_charge_021 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  ((1:ℝ)/16)*(starTerm d θ [0,0,0,0,0,0,10,11,12] [(1,1),(3,1),(5,1)]) ≤ (((1:ℝ)/12)*(starTerm d θ [0,0,0,0,0,0,10,11,12] [(5,1)])+((1:ℝ)/4)*(starTerm d θ [0,0,0,0,0,0,10,11,12] [(1,1),(3,1)])) := by
  have E : starAngle θ [(1,1),(3,1),(5,1)] = (starAngle θ [(5,1)] + starAngle θ [(1,1),(3,1)]) := by
    simp [starAngle] <;> ring
  have H := star_gap_two (1:ℝ) ((1:ℝ)/3) (starAngle θ [(5,1)]) (starAngle θ [(1,1),(3,1)]) (by norm_num) (by norm_num)
  rw [←E] at H
  try simp only [rgap_neg] at H
  norm_num at H
  have B := mul_le_mul_of_nonneg_left H (starProd_nonneg d [0,0,0,0,0,0,10,11,12])
  have D0 := starProduct_drop d [0,0,0,0,0,0,10,11,12] [0,0,0,0,0,0,10,11,12] [] (1:ℝ)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C0 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,10,11,12]) (starProd d.v [0,0,0,0,0,0,10,11,12]) (1:ℝ) ((4:ℝ)/3) (starAngle θ [(5,1)])
    (starProd_nonneg d [0,0,0,0,0,0,10,11,12]) (starProd_nonneg d [0,0,0,0,0,0,10,11,12]) (by norm_num) (by norm_num) D0
  have D1 := starProduct_drop d [0,0,0,0,0,0,10,11,12] [0,0,0,0,0,0,10,11,12] [] (1:ℝ)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C1 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,10,11,12]) (starProd d.v [0,0,0,0,0,0,10,11,12]) (1:ℝ) (4:ℝ) (starAngle θ [(1,1),(3,1)])
    (starProd_nonneg d [0,0,0,0,0,0,10,11,12]) (starProd_nonneg d [0,0,0,0,0,0,10,11,12]) (by norm_num) (by norm_num) D1
  unfold starTerm
  nlinarith only [B,C0,C1]


lemma star_charge_022 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  ((15:ℝ)/16)*(starTerm d θ [0,0,0,0,0,0,10,11,12] [(1,1),(3,1),(5,1)]) ≤ (((15:ℝ)/8)*(starTerm d θ [0,0,0,0,0,0,10,11,12] [(3,1),(5,1)])+((15:ℝ)/8)*(starTerm d θ [0,0,0,0,0,0,10,11,12] [(1,1)])) := by
  have E : starAngle θ [(1,1),(3,1),(5,1)] = (starAngle θ [(3,1),(5,1)] + starAngle θ [(1,1)]) := by
    simp [starAngle] <;> ring
  have H := star_gap_two (1:ℝ) (1:ℝ) (starAngle θ [(3,1),(5,1)]) (starAngle θ [(1,1)]) (by norm_num) (by norm_num)
  rw [←E] at H
  try simp only [rgap_neg] at H
  norm_num at H
  have B := mul_le_mul_of_nonneg_left H (starProd_nonneg d [0,0,0,0,0,0,10,11,12])
  have D0 := starProduct_drop d [0,0,0,0,0,0,10,11,12] [0,0,0,0,0,0,10,11,12] [] (1:ℝ)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C0 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,10,11,12]) (starProd d.v [0,0,0,0,0,0,10,11,12]) (1:ℝ) (2:ℝ) (starAngle θ [(3,1),(5,1)])
    (starProd_nonneg d [0,0,0,0,0,0,10,11,12]) (starProd_nonneg d [0,0,0,0,0,0,10,11,12]) (by norm_num) (by norm_num) D0
  have D1 := starProduct_drop d [0,0,0,0,0,0,10,11,12] [0,0,0,0,0,0,10,11,12] [] (1:ℝ)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C1 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,10,11,12]) (starProd d.v [0,0,0,0,0,0,10,11,12]) (1:ℝ) (2:ℝ) (starAngle θ [(1,1)])
    (starProd_nonneg d [0,0,0,0,0,0,10,11,12]) (starProd_nonneg d [0,0,0,0,0,0,10,11,12]) (by norm_num) (by norm_num) D1
  unfold starTerm
  nlinarith only [B,C0,C1]


lemma star_charge_025 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  ((3:ℝ)/2)*(starTerm d θ [0,0,0,0,0,0,8,10,11,12] [(1,1),(2,1),(3,1)]) ≤ ((3:ℝ)*(starTerm d θ [0,0,0,0,0,0,8,10,11,12] [(2,1)])+((3:ℝ)/2)*(starTerm d θ [0,0,0,0,0,0,10,11,12] [(1,1),(3,1)])) := by
  have E : starAngle θ [(1,1),(2,1),(3,1)] = (starAngle θ [(2,1)] + starAngle θ [(1,1),(3,1)]) := by
    simp [starAngle] <;> ring
  have H := star_gap_two (1:ℝ) (1:ℝ) (starAngle θ [(2,1)]) (starAngle θ [(1,1),(3,1)]) (by norm_num) (by norm_num)
  rw [←E] at H
  try simp only [rgap_neg] at H
  norm_num at H
  have B := mul_le_mul_of_nonneg_left H (starProd_nonneg d [0,0,0,0,0,0,8,10,11,12])
  have D0 := starProduct_drop d [0,0,0,0,0,0,8,10,11,12] [0,0,0,0,0,0,8,10,11,12] [] (1:ℝ)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C0 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,8,10,11,12]) (starProd d.v [0,0,0,0,0,0,8,10,11,12]) (1:ℝ) (2:ℝ) (starAngle θ [(2,1)])
    (starProd_nonneg d [0,0,0,0,0,0,8,10,11,12]) (starProd_nonneg d [0,0,0,0,0,0,8,10,11,12]) (by norm_num) (by norm_num) D0
  have D1 := starProduct_drop d [0,0,0,0,0,0,8,10,11,12] [0,0,0,0,0,0,10,11,12] [8] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C1 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,8,10,11,12]) (starProd d.v [0,0,0,0,0,0,10,11,12]) ((1:ℝ)/2) (2:ℝ) (starAngle θ [(1,1),(3,1)])
    (starProd_nonneg d [0,0,0,0,0,0,8,10,11,12]) (starProd_nonneg d [0,0,0,0,0,0,10,11,12]) (by norm_num) (by norm_num) D1
  unfold starTerm
  nlinarith only [B,C0,C1]


lemma star_charge_026 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  ((1:ℝ)/2)*(starTerm d θ [0,0,0,0,0,0,8,10,11,12] [(1,1),(2,1),(3,1)]) ≤ (((3:ℝ)/2)*(starTerm d θ [0,0,0,0,0,0,8,10,11,12] [(2,1),(3,1)])+((3:ℝ)/8)*(starTerm d θ [0,0,0,0,0,0,10,11,12] [(1,1)])) := by
  have E : starAngle θ [(1,1),(2,1),(3,1)] = (starAngle θ [(2,1),(3,1)] + starAngle θ [(1,1)]) := by
    simp [starAngle] <;> ring
  have H := star_gap_two (1:ℝ) (2:ℝ) (starAngle θ [(2,1),(3,1)]) (starAngle θ [(1,1)]) (by norm_num) (by norm_num)
  rw [←E] at H
  try simp only [rgap_neg] at H
  norm_num at H
  have B := mul_le_mul_of_nonneg_left H (starProd_nonneg d [0,0,0,0,0,0,8,10,11,12])
  have D0 := starProduct_drop d [0,0,0,0,0,0,8,10,11,12] [0,0,0,0,0,0,8,10,11,12] [] (1:ℝ)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C0 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,8,10,11,12]) (starProd d.v [0,0,0,0,0,0,8,10,11,12]) (1:ℝ) (3:ℝ) (starAngle θ [(2,1),(3,1)])
    (starProd_nonneg d [0,0,0,0,0,0,8,10,11,12]) (starProd_nonneg d [0,0,0,0,0,0,8,10,11,12]) (by norm_num) (by norm_num) D0
  have D1 := starProduct_drop d [0,0,0,0,0,0,8,10,11,12] [0,0,0,0,0,0,10,11,12] [8] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C1 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,8,10,11,12]) (starProd d.v [0,0,0,0,0,0,10,11,12]) ((1:ℝ)/2) ((3:ℝ)/2) (starAngle θ [(1,1)])
    (starProd_nonneg d [0,0,0,0,0,0,8,10,11,12]) (starProd_nonneg d [0,0,0,0,0,0,10,11,12]) (by norm_num) (by norm_num) D1
  unfold starTerm
  nlinarith only [B,C0,C1]


lemma star_charge_027 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  ((1:ℝ)/3)*(starTerm d θ [0,0,0,0,0,0,6,8,10,11] [(1,1),(2,1),(3,1)]) ≤ (((1:ℝ)/3)*(starTerm d θ [0,0,0,0,0,0,6,10,11] [(3,1)])+((2:ℝ)/3)*(starTerm d θ [0,0,0,0,0,0,6,8,10,11] [(1,1),(2,1)])) := by
  have E : starAngle θ [(1,1),(2,1),(3,1)] = (starAngle θ [(3,1)] + starAngle θ [(1,1),(2,1)]) := by
    simp [starAngle] <;> ring
  have H := star_gap_two (1:ℝ) (1:ℝ) (starAngle θ [(3,1)]) (starAngle θ [(1,1),(2,1)]) (by norm_num) (by norm_num)
  rw [←E] at H
  try simp only [rgap_neg] at H
  norm_num at H
  have B := mul_le_mul_of_nonneg_left H (starProd_nonneg d [0,0,0,0,0,0,6,8,10,11])
  have D0 := starProduct_drop d [0,0,0,0,0,0,6,8,10,11] [0,0,0,0,0,0,6,10,11] [8] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C0 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,6,8,10,11]) (starProd d.v [0,0,0,0,0,0,6,10,11]) ((1:ℝ)/2) (2:ℝ) (starAngle θ [(3,1)])
    (starProd_nonneg d [0,0,0,0,0,0,6,8,10,11]) (starProd_nonneg d [0,0,0,0,0,0,6,10,11]) (by norm_num) (by norm_num) D0
  have D1 := starProduct_drop d [0,0,0,0,0,0,6,8,10,11] [0,0,0,0,0,0,6,8,10,11] [] (1:ℝ)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C1 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,6,8,10,11]) (starProd d.v [0,0,0,0,0,0,6,8,10,11]) (1:ℝ) (2:ℝ) (starAngle θ [(1,1),(2,1)])
    (starProd_nonneg d [0,0,0,0,0,0,6,8,10,11]) (starProd_nonneg d [0,0,0,0,0,0,6,8,10,11]) (by norm_num) (by norm_num) D1
  unfold starTerm
  nlinarith only [B,C0,C1]


lemma star_charge_028 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  ((2:ℝ)/3)*(starTerm d θ [0,0,0,0,0,0,6,8,10,11] [(1,1),(2,1),(3,1)]) ≤ ((1:ℝ)*(starTerm d θ [0,0,0,0,0,0,6,8,10] [(2,1)])+(1:ℝ)*(starTerm d θ [0,0,0,0,0,0,6,10,11] [(1,1),(3,1)])) := by
  have E : starAngle θ [(1,1),(2,1),(3,1)] = (starAngle θ [(2,1)] + starAngle θ [(1,1),(3,1)]) := by
    simp [starAngle] <;> ring
  have H := star_gap_two (1:ℝ) ((1:ℝ)/2) (starAngle θ [(2,1)]) (starAngle θ [(1,1),(3,1)]) (by norm_num) (by norm_num)
  rw [←E] at H
  try simp only [rgap_neg] at H
  norm_num at H
  have B := mul_le_mul_of_nonneg_left H (starProd_nonneg d [0,0,0,0,0,0,6,8,10,11])
  have D0 := starProduct_drop d [0,0,0,0,0,0,6,8,10,11] [0,0,0,0,0,0,6,8,10] [11] (1:ℝ)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C0 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,6,8,10,11]) (starProd d.v [0,0,0,0,0,0,6,8,10]) (1:ℝ) ((3:ℝ)/2) (starAngle θ [(2,1)])
    (starProd_nonneg d [0,0,0,0,0,0,6,8,10,11]) (starProd_nonneg d [0,0,0,0,0,0,6,8,10]) (by norm_num) (by norm_num) D0
  have D1 := starProduct_drop d [0,0,0,0,0,0,6,8,10,11] [0,0,0,0,0,0,6,10,11] [8] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C1 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,6,8,10,11]) (starProd d.v [0,0,0,0,0,0,6,10,11]) ((1:ℝ)/2) (3:ℝ) (starAngle θ [(1,1),(3,1)])
    (starProd_nonneg d [0,0,0,0,0,0,6,8,10,11]) (starProd_nonneg d [0,0,0,0,0,0,6,10,11]) (by norm_num) (by norm_num) D1
  unfold starTerm
  nlinarith only [B,C0,C1]


lemma star_charge_029 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  ((1:ℝ)/4)*(starTerm d θ [0,0,0,0,0,0,1,8,10,11] [(1,1),(2,1),(3,1)]) ≤ (((3:ℝ)/16)*(starTerm d θ [0,0,0,0,0,0,1,10,11] [(3,1)])+((3:ℝ)/4)*(starTerm d θ [0,0,0,0,0,0,1,8,10] [(1,1),(2,1)])) := by
  have E : starAngle θ [(1,1),(2,1),(3,1)] = (starAngle θ [(3,1)] + starAngle θ [(1,1),(2,1)]) := by
    simp [starAngle] <;> ring
  have H := star_gap_two (1:ℝ) ((1:ℝ)/2) (starAngle θ [(3,1)]) (starAngle θ [(1,1),(2,1)]) (by norm_num) (by norm_num)
  rw [←E] at H
  try simp only [rgap_neg] at H
  norm_num at H
  have B := mul_le_mul_of_nonneg_left H (starProd_nonneg d [0,0,0,0,0,0,1,8,10,11])
  have D0 := starProduct_drop d [0,0,0,0,0,0,1,8,10,11] [0,0,0,0,0,0,1,10,11] [8] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C0 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,1,8,10,11]) (starProd d.v [0,0,0,0,0,0,1,10,11]) ((1:ℝ)/2) ((3:ℝ)/2) (starAngle θ [(3,1)])
    (starProd_nonneg d [0,0,0,0,0,0,1,8,10,11]) (starProd_nonneg d [0,0,0,0,0,0,1,10,11]) (by norm_num) (by norm_num) D0
  have D1 := starProduct_drop d [0,0,0,0,0,0,1,8,10,11] [0,0,0,0,0,0,1,8,10] [11] (1:ℝ)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C1 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,1,8,10,11]) (starProd d.v [0,0,0,0,0,0,1,8,10]) (1:ℝ) (3:ℝ) (starAngle θ [(1,1),(2,1)])
    (starProd_nonneg d [0,0,0,0,0,0,1,8,10,11]) (starProd_nonneg d [0,0,0,0,0,0,1,8,10]) (by norm_num) (by norm_num) D1
  unfold starTerm
  nlinarith only [B,C0,C1]


lemma star_charge_030 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  ((1:ℝ)/2)*(starTerm d θ [0,0,0,0,0,0,1,8,10,11] [(1,1),(2,1),(3,1)]) ≤ ((2:ℝ)*(starTerm d θ [0,0,0,0,0,0,1,8,10] [(2,1)])+((1:ℝ)/3)*(starTerm d θ [0,0,0,0,0,0,1,10,11] [(1,1),(3,1)])) := by
  have E : starAngle θ [(1,1),(2,1),(3,1)] = (starAngle θ [(2,1)] + starAngle θ [(1,1),(3,1)]) := by
    simp [starAngle] <;> ring
  have H := star_gap_two (1:ℝ) (3:ℝ) (starAngle θ [(2,1)]) (starAngle θ [(1,1),(3,1)]) (by norm_num) (by norm_num)
  rw [←E] at H
  try simp only [rgap_neg] at H
  norm_num at H
  have B := mul_le_mul_of_nonneg_left H (starProd_nonneg d [0,0,0,0,0,0,1,8,10,11])
  have D0 := starProduct_drop d [0,0,0,0,0,0,1,8,10,11] [0,0,0,0,0,0,1,8,10] [11] (1:ℝ)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C0 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,1,8,10,11]) (starProd d.v [0,0,0,0,0,0,1,8,10]) (1:ℝ) (4:ℝ) (starAngle θ [(2,1)])
    (starProd_nonneg d [0,0,0,0,0,0,1,8,10,11]) (starProd_nonneg d [0,0,0,0,0,0,1,8,10]) (by norm_num) (by norm_num) D0
  have D1 := starProduct_drop d [0,0,0,0,0,0,1,8,10,11] [0,0,0,0,0,0,1,10,11] [8] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C1 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,1,8,10,11]) (starProd d.v [0,0,0,0,0,0,1,10,11]) ((1:ℝ)/2) ((4:ℝ)/3) (starAngle θ [(1,1),(3,1)])
    (starProd_nonneg d [0,0,0,0,0,0,1,8,10,11]) (starProd_nonneg d [0,0,0,0,0,0,1,10,11]) (by norm_num) (by norm_num) D1
  unfold starTerm
  nlinarith only [B,C0,C1]


lemma star_charge_031 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  ((1:ℝ)/4)*(starTerm d θ [0,0,0,0,0,0,1,8,10,11] [(1,1),(2,1),(3,1)]) ≤ ((1:ℝ)*(starTerm d θ [0,0,0,0,0,0,1,8,10,11] [(2,1),(3,1)])+((1:ℝ)/6)*(starTerm d θ [0,0,0,0,0,0,1,10,11] [(1,1)])) := by
  have E : starAngle θ [(1,1),(2,1),(3,1)] = (starAngle θ [(2,1),(3,1)] + starAngle θ [(1,1)]) := by
    simp [starAngle] <;> ring
  have H := star_gap_two (1:ℝ) (3:ℝ) (starAngle θ [(2,1),(3,1)]) (starAngle θ [(1,1)]) (by norm_num) (by norm_num)
  rw [←E] at H
  try simp only [rgap_neg] at H
  norm_num at H
  have B := mul_le_mul_of_nonneg_left H (starProd_nonneg d [0,0,0,0,0,0,1,8,10,11])
  have D0 := starProduct_drop d [0,0,0,0,0,0,1,8,10,11] [0,0,0,0,0,0,1,8,10,11] [] (1:ℝ)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C0 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,1,8,10,11]) (starProd d.v [0,0,0,0,0,0,1,8,10,11]) (1:ℝ) (4:ℝ) (starAngle θ [(2,1),(3,1)])
    (starProd_nonneg d [0,0,0,0,0,0,1,8,10,11]) (starProd_nonneg d [0,0,0,0,0,0,1,8,10,11]) (by norm_num) (by norm_num) D0
  have D1 := starProduct_drop d [0,0,0,0,0,0,1,8,10,11] [0,0,0,0,0,0,1,10,11] [8] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C1 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,1,8,10,11]) (starProd d.v [0,0,0,0,0,0,1,10,11]) ((1:ℝ)/2) ((4:ℝ)/3) (starAngle θ [(1,1)])
    (starProd_nonneg d [0,0,0,0,0,0,1,8,10,11]) (starProd_nonneg d [0,0,0,0,0,0,1,10,11]) (by norm_num) (by norm_num) D1
  unfold starTerm
  nlinarith only [B,C0,C1]


lemma star_charge_039 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  ((13:ℝ)/22)*(starTerm d θ [0,0,0,0,0,0,8,9,10,11] [(1,1),(2,1),(3,1),(4,1)]) ≤ (((39:ℝ)/88)*(starTerm d θ [0,0,0,0,0,0,8,10,11] [(2,1)])+((39:ℝ)/44)*(starTerm d θ [0,0,0,0,0,0,9,10,11] [(1,1),(3,1),(4,1)])) := by
  have E : starAngle θ [(1,1),(2,1),(3,1),(4,1)] = (starAngle θ [(2,1)] + starAngle θ [(1,1),(3,1),(4,1)]) := by
    simp [starAngle] <;> ring
  have H := star_gap_two (1:ℝ) ((1:ℝ)/2) (starAngle θ [(2,1)]) (starAngle θ [(1,1),(3,1),(4,1)]) (by norm_num) (by norm_num)
  rw [←E] at H
  try simp only [rgap_neg] at H
  norm_num at H
  have B := mul_le_mul_of_nonneg_left H (starProd_nonneg d [0,0,0,0,0,0,8,9,10,11])
  have D0 := starProduct_drop d [0,0,0,0,0,0,8,9,10,11] [0,0,0,0,0,0,8,10,11] [9] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C0 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,8,9,10,11]) (starProd d.v [0,0,0,0,0,0,8,10,11]) ((1:ℝ)/2) ((3:ℝ)/2) (starAngle θ [(2,1)])
    (starProd_nonneg d [0,0,0,0,0,0,8,9,10,11]) (starProd_nonneg d [0,0,0,0,0,0,8,10,11]) (by norm_num) (by norm_num) D0
  have D1 := starProduct_drop d [0,0,0,0,0,0,8,9,10,11] [0,0,0,0,0,0,9,10,11] [8] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C1 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,8,9,10,11]) (starProd d.v [0,0,0,0,0,0,9,10,11]) ((1:ℝ)/2) (3:ℝ) (starAngle θ [(1,1),(3,1),(4,1)])
    (starProd_nonneg d [0,0,0,0,0,0,8,9,10,11]) (starProd_nonneg d [0,0,0,0,0,0,9,10,11]) (by norm_num) (by norm_num) D1
  unfold starTerm
  nlinarith only [B,C0,C1]


lemma star_charge_040 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  ((9:ℝ)/22)*(starTerm d θ [0,0,0,0,0,0,8,9,10,11] [(1,1),(2,1),(3,1),(4,1)]) ≤ (((3:ℝ)/11)*(starTerm d θ [0,0,0,0,0,0,8,10,11] [(2,1),(3,1)])+((9:ℝ)/11)*(starTerm d θ [0,0,0,0,0,0,9,10,11] [(1,1),(4,1)])) := by
  have E : starAngle θ [(1,1),(2,1),(3,1),(4,1)] = (starAngle θ [(2,1),(3,1)] + starAngle θ [(1,1),(4,1)]) := by
    simp [starAngle] <;> ring
  have H := star_gap_two (1:ℝ) ((1:ℝ)/3) (starAngle θ [(2,1),(3,1)]) (starAngle θ [(1,1),(4,1)]) (by norm_num) (by norm_num)
  rw [←E] at H
  try simp only [rgap_neg] at H
  norm_num at H
  have B := mul_le_mul_of_nonneg_left H (starProd_nonneg d [0,0,0,0,0,0,8,9,10,11])
  have D0 := starProduct_drop d [0,0,0,0,0,0,8,9,10,11] [0,0,0,0,0,0,8,10,11] [9] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C0 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,8,9,10,11]) (starProd d.v [0,0,0,0,0,0,8,10,11]) ((1:ℝ)/2) ((4:ℝ)/3) (starAngle θ [(2,1),(3,1)])
    (starProd_nonneg d [0,0,0,0,0,0,8,9,10,11]) (starProd_nonneg d [0,0,0,0,0,0,8,10,11]) (by norm_num) (by norm_num) D0
  have D1 := starProduct_drop d [0,0,0,0,0,0,8,9,10,11] [0,0,0,0,0,0,9,10,11] [8] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C1 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,8,9,10,11]) (starProd d.v [0,0,0,0,0,0,9,10,11]) ((1:ℝ)/2) (4:ℝ) (starAngle θ [(1,1),(4,1)])
    (starProd_nonneg d [0,0,0,0,0,0,8,9,10,11]) (starProd_nonneg d [0,0,0,0,0,0,9,10,11]) (by norm_num) (by norm_num) D1
  unfold starTerm
  nlinarith only [B,C0,C1]


lemma star_charge_047 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  ((1:ℝ)/3)*(starTerm d θ [0,0,0,0,0,0,8,9,10,11,12] [(1,1),(2,1),(3,1),(4,1),(5,1)]) ≤ (((1:ℝ)/8)*(starTerm d θ [0,0,0,0,0,0,10,11,12] [(3,1),(5,1)])+(1:ℝ)*(starTerm d θ [0,0,0,0,0,0,8,9,10] [(1,1),(2,1),(4,1)])) := by
  have E : starAngle θ [(1,1),(2,1),(3,1),(4,1),(5,1)] = (starAngle θ [(3,1),(5,1)] + starAngle θ [(1,1),(2,1),(4,1)]) := by
    simp [starAngle] <;> ring
  have H := star_gap_two (1:ℝ) ((1:ℝ)/2) (starAngle θ [(3,1),(5,1)]) (starAngle θ [(1,1),(2,1),(4,1)]) (by norm_num) (by norm_num)
  rw [←E] at H
  try simp only [rgap_neg] at H
  norm_num at H
  have B := mul_le_mul_of_nonneg_left H (starProd_nonneg d [0,0,0,0,0,0,8,9,10,11,12])
  have D0 := starProduct_drop d [0,0,0,0,0,0,8,9,10,11,12] [0,0,0,0,0,0,10,11,12] [8,9] ((1:ℝ)/4)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C0 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,8,9,10,11,12]) (starProd d.v [0,0,0,0,0,0,10,11,12]) ((1:ℝ)/4) ((3:ℝ)/2) (starAngle θ [(3,1),(5,1)])
    (starProd_nonneg d [0,0,0,0,0,0,8,9,10,11,12]) (starProd_nonneg d [0,0,0,0,0,0,10,11,12]) (by norm_num) (by norm_num) D0
  have D1 := starProduct_drop d [0,0,0,0,0,0,8,9,10,11,12] [0,0,0,0,0,0,8,9,10] [11,12] (1:ℝ)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C1 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,8,9,10,11,12]) (starProd d.v [0,0,0,0,0,0,8,9,10]) (1:ℝ) (3:ℝ) (starAngle θ [(1,1),(2,1),(4,1)])
    (starProd_nonneg d [0,0,0,0,0,0,8,9,10,11,12]) (starProd_nonneg d [0,0,0,0,0,0,8,9,10]) (by norm_num) (by norm_num) D1
  unfold starTerm
  nlinarith only [B,C0,C1]


lemma star_charge_048 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  ((2:ℝ)/3)*(starTerm d θ [0,0,0,0,0,0,8,9,10,11,12] [(1,1),(2,1),(3,1),(4,1),(5,1)]) ≤ (((1:ℝ)/2)*(starTerm d θ [0,0,0,0,0,0,8,11,12] [(2,1),(3,1),(5,1)])+(1:ℝ)*(starTerm d θ [0,0,0,0,0,0,9,10,12] [(1,1),(4,1)])) := by
  have E : starAngle θ [(1,1),(2,1),(3,1),(4,1),(5,1)] = (starAngle θ [(2,1),(3,1),(5,1)] + starAngle θ [(1,1),(4,1)]) := by
    simp [starAngle] <;> ring
  have H := star_gap_two (1:ℝ) ((1:ℝ)/2) (starAngle θ [(2,1),(3,1),(5,1)]) (starAngle θ [(1,1),(4,1)]) (by norm_num) (by norm_num)
  rw [←E] at H
  try simp only [rgap_neg] at H
  norm_num at H
  have B := mul_le_mul_of_nonneg_left H (starProd_nonneg d [0,0,0,0,0,0,8,9,10,11,12])
  have D0 := starProduct_drop d [0,0,0,0,0,0,8,9,10,11,12] [0,0,0,0,0,0,8,11,12] [9,10] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C0 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,8,9,10,11,12]) (starProd d.v [0,0,0,0,0,0,8,11,12]) ((1:ℝ)/2) ((3:ℝ)/2) (starAngle θ [(2,1),(3,1),(5,1)])
    (starProd_nonneg d [0,0,0,0,0,0,8,9,10,11,12]) (starProd_nonneg d [0,0,0,0,0,0,8,11,12]) (by norm_num) (by norm_num) D0
  have D1 := starProduct_drop d [0,0,0,0,0,0,8,9,10,11,12] [0,0,0,0,0,0,9,10,12] [8,11] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C1 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,8,9,10,11,12]) (starProd d.v [0,0,0,0,0,0,9,10,12]) ((1:ℝ)/2) (3:ℝ) (starAngle θ [(1,1),(4,1)])
    (starProd_nonneg d [0,0,0,0,0,0,8,9,10,11,12]) (starProd_nonneg d [0,0,0,0,0,0,9,10,12]) (by norm_num) (by norm_num) D1
  unfold starTerm
  nlinarith only [B,C0,C1]


lemma star_charge_055 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  ((62:ℝ)/99)*(starTerm d θ [0,0,0,0,0,0,7,9,11,12] [(0,1),(3,1),(4,1),(5,1)]) ≤ (((31:ℝ)/66)*(starTerm d θ [0,0,0,0,0,0,9,11,12] [(4,1)])+((31:ℝ)/33)*(starTerm d θ [0,0,0,0,0,0,7,11,12] [(0,1),(3,1),(5,1)])) := by
  have E : starAngle θ [(0,1),(3,1),(4,1),(5,1)] = (starAngle θ [(4,1)] + starAngle θ [(0,1),(3,1),(5,1)]) := by
    simp [starAngle] <;> ring
  have H := star_gap_two (1:ℝ) ((1:ℝ)/2) (starAngle θ [(4,1)]) (starAngle θ [(0,1),(3,1),(5,1)]) (by norm_num) (by norm_num)
  rw [←E] at H
  try simp only [rgap_neg] at H
  norm_num at H
  have B := mul_le_mul_of_nonneg_left H (starProd_nonneg d [0,0,0,0,0,0,7,9,11,12])
  have D0 := starProduct_drop d [0,0,0,0,0,0,7,9,11,12] [0,0,0,0,0,0,9,11,12] [7] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C0 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,7,9,11,12]) (starProd d.v [0,0,0,0,0,0,9,11,12]) ((1:ℝ)/2) ((3:ℝ)/2) (starAngle θ [(4,1)])
    (starProd_nonneg d [0,0,0,0,0,0,7,9,11,12]) (starProd_nonneg d [0,0,0,0,0,0,9,11,12]) (by norm_num) (by norm_num) D0
  have D1 := starProduct_drop d [0,0,0,0,0,0,7,9,11,12] [0,0,0,0,0,0,7,11,12] [9] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C1 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,7,9,11,12]) (starProd d.v [0,0,0,0,0,0,7,11,12]) ((1:ℝ)/2) (3:ℝ) (starAngle θ [(0,1),(3,1),(5,1)])
    (starProd_nonneg d [0,0,0,0,0,0,7,9,11,12]) (starProd_nonneg d [0,0,0,0,0,0,7,11,12]) (by norm_num) (by norm_num) D1
  unfold starTerm
  nlinarith only [B,C0,C1]


lemma star_charge_056 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  ((37:ℝ)/99)*(starTerm d θ [0,0,0,0,0,0,7,9,11,12] [(0,1),(3,1),(4,1),(5,1)]) ≤ (((37:ℝ)/99)*(starTerm d θ [0,0,0,0,0,0,9,11,12] [(4,1),(5,1)])+((37:ℝ)/99)*(starTerm d θ [0,0,0,0,0,0,7,11,12] [(0,1),(3,1)])) := by
  have E : starAngle θ [(0,1),(3,1),(4,1),(5,1)] = (starAngle θ [(4,1),(5,1)] + starAngle θ [(0,1),(3,1)]) := by
    simp [starAngle] <;> ring
  have H := star_gap_two (1:ℝ) (1:ℝ) (starAngle θ [(4,1),(5,1)]) (starAngle θ [(0,1),(3,1)]) (by norm_num) (by norm_num)
  rw [←E] at H
  try simp only [rgap_neg] at H
  norm_num at H
  have B := mul_le_mul_of_nonneg_left H (starProd_nonneg d [0,0,0,0,0,0,7,9,11,12])
  have D0 := starProduct_drop d [0,0,0,0,0,0,7,9,11,12] [0,0,0,0,0,0,9,11,12] [7] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C0 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,7,9,11,12]) (starProd d.v [0,0,0,0,0,0,9,11,12]) ((1:ℝ)/2) (2:ℝ) (starAngle θ [(4,1),(5,1)])
    (starProd_nonneg d [0,0,0,0,0,0,7,9,11,12]) (starProd_nonneg d [0,0,0,0,0,0,9,11,12]) (by norm_num) (by norm_num) D0
  have D1 := starProduct_drop d [0,0,0,0,0,0,7,9,11,12] [0,0,0,0,0,0,7,11,12] [9] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C1 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,7,9,11,12]) (starProd d.v [0,0,0,0,0,0,7,11,12]) ((1:ℝ)/2) (2:ℝ) (starAngle θ [(0,1),(3,1)])
    (starProd_nonneg d [0,0,0,0,0,0,7,9,11,12]) (starProd_nonneg d [0,0,0,0,0,0,7,11,12]) (by norm_num) (by norm_num) D1
  unfold starTerm
  nlinarith only [B,C0,C1]


lemma star_charge_066 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  (2:ℝ)*(starTerm d θ [0,0,0,0,0,0,7,10,11,12] [(0,1),(1,1),(5,1)]) ≤ ((2:ℝ)*(starTerm d θ [0,0,0,0,0,0,10,11,12] [(1,1),(5,1)])+(4:ℝ)*(starTerm d θ [0,0,0,0,0,0,7,10,11,12] [(0,1)])) := by
  have E : starAngle θ [(0,1),(1,1),(5,1)] = (starAngle θ [(1,1),(5,1)] + starAngle θ [(0,1)]) := by
    simp [starAngle] <;> ring
  have H := star_gap_two (1:ℝ) (1:ℝ) (starAngle θ [(1,1),(5,1)]) (starAngle θ [(0,1)]) (by norm_num) (by norm_num)
  rw [←E] at H
  try simp only [rgap_neg] at H
  norm_num at H
  have B := mul_le_mul_of_nonneg_left H (starProd_nonneg d [0,0,0,0,0,0,7,10,11,12])
  have D0 := starProduct_drop d [0,0,0,0,0,0,7,10,11,12] [0,0,0,0,0,0,10,11,12] [7] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C0 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,7,10,11,12]) (starProd d.v [0,0,0,0,0,0,10,11,12]) ((1:ℝ)/2) (2:ℝ) (starAngle θ [(1,1),(5,1)])
    (starProd_nonneg d [0,0,0,0,0,0,7,10,11,12]) (starProd_nonneg d [0,0,0,0,0,0,10,11,12]) (by norm_num) (by norm_num) D0
  have D1 := starProduct_drop d [0,0,0,0,0,0,7,10,11,12] [0,0,0,0,0,0,7,10,11,12] [] (1:ℝ)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C1 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,7,10,11,12]) (starProd d.v [0,0,0,0,0,0,7,10,11,12]) (1:ℝ) (2:ℝ) (starAngle θ [(0,1)])
    (starProd_nonneg d [0,0,0,0,0,0,7,10,11,12]) (starProd_nonneg d [0,0,0,0,0,0,7,10,11,12]) (by norm_num) (by norm_num) D1
  unfold starTerm
  nlinarith only [B,C0,C1]


lemma star_charge_067 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  ((1:ℝ)/12)*(starTerm d θ [0,0,0,0,0,0,5,7,10,12] [(0,1),(1,1),(5,1)]) ≤ (((1:ℝ)/12)*(starTerm d θ [0,0,0,0,0,0,5,10,12] [(1,1)])+((1:ℝ)/6)*(starTerm d θ [0,0,0,0,0,0,5,7,12] [(0,1),(5,1)])) := by
  have E : starAngle θ [(0,1),(1,1),(5,1)] = (starAngle θ [(1,1)] + starAngle θ [(0,1),(5,1)]) := by
    simp [starAngle] <;> ring
  have H := star_gap_two (1:ℝ) (1:ℝ) (starAngle θ [(1,1)]) (starAngle θ [(0,1),(5,1)]) (by norm_num) (by norm_num)
  rw [←E] at H
  try simp only [rgap_neg] at H
  norm_num at H
  have B := mul_le_mul_of_nonneg_left H (starProd_nonneg d [0,0,0,0,0,0,5,7,10,12])
  have D0 := starProduct_drop d [0,0,0,0,0,0,5,7,10,12] [0,0,0,0,0,0,5,10,12] [7] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C0 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,5,7,10,12]) (starProd d.v [0,0,0,0,0,0,5,10,12]) ((1:ℝ)/2) (2:ℝ) (starAngle θ [(1,1)])
    (starProd_nonneg d [0,0,0,0,0,0,5,7,10,12]) (starProd_nonneg d [0,0,0,0,0,0,5,10,12]) (by norm_num) (by norm_num) D0
  have D1 := starProduct_drop d [0,0,0,0,0,0,5,7,10,12] [0,0,0,0,0,0,5,7,12] [10] (1:ℝ)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C1 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,5,7,10,12]) (starProd d.v [0,0,0,0,0,0,5,7,12]) (1:ℝ) (2:ℝ) (starAngle θ [(0,1),(5,1)])
    (starProd_nonneg d [0,0,0,0,0,0,5,7,10,12]) (starProd_nonneg d [0,0,0,0,0,0,5,7,12]) (by norm_num) (by norm_num) D1
  unfold starTerm
  nlinarith only [B,C0,C1]


lemma star_charge_068 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  ((1:ℝ)/4)*(starTerm d θ [0,0,0,0,0,0,5,7,10,12] [(0,1),(1,1),(5,1)]) ≤ (((1:ℝ)/6)*(starTerm d θ [0,0,0,0,0,0,5,10,12] [(1,1)])+(1:ℝ)*(starTerm d θ [0,0,0,0,0,0,5,7,10,12] [(0,1),(5,1)])) := by
  have E : starAngle θ [(0,1),(1,1),(5,1)] = (starAngle θ [(1,1)] + starAngle θ [(0,1),(5,1)]) := by
    simp [starAngle] <;> ring
  have H := star_gap_two (1:ℝ) ((1:ℝ)/3) (starAngle θ [(1,1)]) (starAngle θ [(0,1),(5,1)]) (by norm_num) (by norm_num)
  rw [←E] at H
  try simp only [rgap_neg] at H
  norm_num at H
  have B := mul_le_mul_of_nonneg_left H (starProd_nonneg d [0,0,0,0,0,0,5,7,10,12])
  have D0 := starProduct_drop d [0,0,0,0,0,0,5,7,10,12] [0,0,0,0,0,0,5,10,12] [7] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C0 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,5,7,10,12]) (starProd d.v [0,0,0,0,0,0,5,10,12]) ((1:ℝ)/2) ((4:ℝ)/3) (starAngle θ [(1,1)])
    (starProd_nonneg d [0,0,0,0,0,0,5,7,10,12]) (starProd_nonneg d [0,0,0,0,0,0,5,10,12]) (by norm_num) (by norm_num) D0
  have D1 := starProduct_drop d [0,0,0,0,0,0,5,7,10,12] [0,0,0,0,0,0,5,7,10,12] [] (1:ℝ)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C1 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,5,7,10,12]) (starProd d.v [0,0,0,0,0,0,5,7,10,12]) (1:ℝ) (4:ℝ) (starAngle θ [(0,1),(5,1)])
    (starProd_nonneg d [0,0,0,0,0,0,5,7,10,12]) (starProd_nonneg d [0,0,0,0,0,0,5,7,10,12]) (by norm_num) (by norm_num) D1
  unfold starTerm
  nlinarith only [B,C0,C1]


lemma star_charge_069 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  ((2:ℝ)/3)*(starTerm d θ [0,0,0,0,0,0,5,7,10,12] [(0,1),(1,1),(5,1)]) ≤ ((1:ℝ)*(starTerm d θ [0,0,0,0,0,0,5,10,12] [(1,1),(5,1)])+(1:ℝ)*(starTerm d θ [0,0,0,0,0,0,5,7,12] [(0,1)])) := by
  have E : starAngle θ [(0,1),(1,1),(5,1)] = (starAngle θ [(1,1),(5,1)] + starAngle θ [(0,1)]) := by
    simp [starAngle] <;> ring
  have H := star_gap_two (1:ℝ) (2:ℝ) (starAngle θ [(1,1),(5,1)]) (starAngle θ [(0,1)]) (by norm_num) (by norm_num)
  rw [←E] at H
  try simp only [rgap_neg] at H
  norm_num at H
  have B := mul_le_mul_of_nonneg_left H (starProd_nonneg d [0,0,0,0,0,0,5,7,10,12])
  have D0 := starProduct_drop d [0,0,0,0,0,0,5,7,10,12] [0,0,0,0,0,0,5,10,12] [7] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C0 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,5,7,10,12]) (starProd d.v [0,0,0,0,0,0,5,10,12]) ((1:ℝ)/2) (3:ℝ) (starAngle θ [(1,1),(5,1)])
    (starProd_nonneg d [0,0,0,0,0,0,5,7,10,12]) (starProd_nonneg d [0,0,0,0,0,0,5,10,12]) (by norm_num) (by norm_num) D0
  have D1 := starProduct_drop d [0,0,0,0,0,0,5,7,10,12] [0,0,0,0,0,0,5,7,12] [10] (1:ℝ)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C1 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,5,7,10,12]) (starProd d.v [0,0,0,0,0,0,5,7,12]) (1:ℝ) ((3:ℝ)/2) (starAngle θ [(0,1)])
    (starProd_nonneg d [0,0,0,0,0,0,5,7,10,12]) (starProd_nonneg d [0,0,0,0,0,0,5,7,12]) (by norm_num) (by norm_num) D1
  unfold starTerm
  nlinarith only [B,C0,C1]


lemma star_charge_070 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  (1:ℝ)*(starTerm d θ [0,0,0,0,0,0,4,7,10,12] [(0,1),(1,1),(5,1)]) ≤ ((1:ℝ)*(starTerm d θ [0,0,0,0,0,0,4,10,12] [(5,1)])+(2:ℝ)*(starTerm d θ [0,0,0,0,0,0,4,7,10] [(0,1),(1,1)])) := by
  have E : starAngle θ [(0,1),(1,1),(5,1)] = (starAngle θ [(5,1)] + starAngle θ [(0,1),(1,1)]) := by
    simp [starAngle] <;> ring
  have H := star_gap_two (1:ℝ) (1:ℝ) (starAngle θ [(5,1)]) (starAngle θ [(0,1),(1,1)]) (by norm_num) (by norm_num)
  rw [←E] at H
  try simp only [rgap_neg] at H
  norm_num at H
  have B := mul_le_mul_of_nonneg_left H (starProd_nonneg d [0,0,0,0,0,0,4,7,10,12])
  have D0 := starProduct_drop d [0,0,0,0,0,0,4,7,10,12] [0,0,0,0,0,0,4,10,12] [7] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C0 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,4,7,10,12]) (starProd d.v [0,0,0,0,0,0,4,10,12]) ((1:ℝ)/2) (2:ℝ) (starAngle θ [(5,1)])
    (starProd_nonneg d [0,0,0,0,0,0,4,7,10,12]) (starProd_nonneg d [0,0,0,0,0,0,4,10,12]) (by norm_num) (by norm_num) D0
  have D1 := starProduct_drop d [0,0,0,0,0,0,4,7,10,12] [0,0,0,0,0,0,4,7,10] [12] (1:ℝ)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C1 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,4,7,10,12]) (starProd d.v [0,0,0,0,0,0,4,7,10]) (1:ℝ) (2:ℝ) (starAngle θ [(0,1),(1,1)])
    (starProd_nonneg d [0,0,0,0,0,0,4,7,10,12]) (starProd_nonneg d [0,0,0,0,0,0,4,7,10]) (by norm_num) (by norm_num) D1
  unfold starTerm
  nlinarith only [B,C0,C1]


lemma star_charge_080 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  (1:ℝ)*(starTerm d θ [0,0,0,0,0,0,7,9,10,12] [(0,1),(1,1),(4,1),(5,1)]) ≤ (((2:ℝ)/3)*(starTerm d θ [0,0,0,0,0,0,9,10,12] [(1,1),(4,1),(5,1)])+(2:ℝ)*(starTerm d θ [0,0,0,0,0,0,7,10,12] [(0,1)])) := by
  have E : starAngle θ [(0,1),(1,1),(4,1),(5,1)] = (starAngle θ [(1,1),(4,1),(5,1)] + starAngle θ [(0,1)]) := by
    simp [starAngle] <;> ring
  have H := star_gap_two (1:ℝ) ((1:ℝ)/3) (starAngle θ [(1,1),(4,1),(5,1)]) (starAngle θ [(0,1)]) (by norm_num) (by norm_num)
  rw [←E] at H
  try simp only [rgap_neg] at H
  norm_num at H
  have B := mul_le_mul_of_nonneg_left H (starProd_nonneg d [0,0,0,0,0,0,7,9,10,12])
  have D0 := starProduct_drop d [0,0,0,0,0,0,7,9,10,12] [0,0,0,0,0,0,9,10,12] [7] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C0 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,7,9,10,12]) (starProd d.v [0,0,0,0,0,0,9,10,12]) ((1:ℝ)/2) ((4:ℝ)/3) (starAngle θ [(1,1),(4,1),(5,1)])
    (starProd_nonneg d [0,0,0,0,0,0,7,9,10,12]) (starProd_nonneg d [0,0,0,0,0,0,9,10,12]) (by norm_num) (by norm_num) D0
  have D1 := starProduct_drop d [0,0,0,0,0,0,7,9,10,12] [0,0,0,0,0,0,7,10,12] [9] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C1 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,7,9,10,12]) (starProd d.v [0,0,0,0,0,0,7,10,12]) ((1:ℝ)/2) (4:ℝ) (starAngle θ [(0,1)])
    (starProd_nonneg d [0,0,0,0,0,0,7,9,10,12]) (starProd_nonneg d [0,0,0,0,0,0,7,10,12]) (by norm_num) (by norm_num) D1
  unfold starTerm
  nlinarith only [B,C0,C1]


lemma star_charge_083 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  ((9:ℝ)/22)*(starTerm d θ [0,0,0,0,0,0,7,9,10,11,12] [(0,1),(1,1),(3,1),(4,1),(5,1)]) ≤ (((3:ℝ)/11)*(starTerm d θ [0,0,0,0,0,0,9,11,12] [(4,1),(5,1)])+((9:ℝ)/11)*(starTerm d θ [0,0,0,0,0,0,7,10,11] [(0,1),(1,1),(3,1)])) := by
  have E : starAngle θ [(0,1),(1,1),(3,1),(4,1),(5,1)] = (starAngle θ [(4,1),(5,1)] + starAngle θ [(0,1),(1,1),(3,1)]) := by
    simp [starAngle] <;> ring
  have H := star_gap_two (1:ℝ) ((1:ℝ)/3) (starAngle θ [(4,1),(5,1)]) (starAngle θ [(0,1),(1,1),(3,1)]) (by norm_num) (by norm_num)
  rw [←E] at H
  try simp only [rgap_neg] at H
  norm_num at H
  have B := mul_le_mul_of_nonneg_left H (starProd_nonneg d [0,0,0,0,0,0,7,9,10,11,12])
  have D0 := starProduct_drop d [0,0,0,0,0,0,7,9,10,11,12] [0,0,0,0,0,0,9,11,12] [7,10] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C0 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,7,9,10,11,12]) (starProd d.v [0,0,0,0,0,0,9,11,12]) ((1:ℝ)/2) ((4:ℝ)/3) (starAngle θ [(4,1),(5,1)])
    (starProd_nonneg d [0,0,0,0,0,0,7,9,10,11,12]) (starProd_nonneg d [0,0,0,0,0,0,9,11,12]) (by norm_num) (by norm_num) D0
  have D1 := starProduct_drop d [0,0,0,0,0,0,7,9,10,11,12] [0,0,0,0,0,0,7,10,11] [9,12] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C1 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,7,9,10,11,12]) (starProd d.v [0,0,0,0,0,0,7,10,11]) ((1:ℝ)/2) (4:ℝ) (starAngle θ [(0,1),(1,1),(3,1)])
    (starProd_nonneg d [0,0,0,0,0,0,7,9,10,11,12]) (starProd_nonneg d [0,0,0,0,0,0,7,10,11]) (by norm_num) (by norm_num) D1
  unfold starTerm
  nlinarith only [B,C0,C1]


lemma star_charge_084 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  ((1:ℝ)/11)*(starTerm d θ [0,0,0,0,0,0,7,9,10,11,12] [(0,1),(1,1),(3,1),(4,1),(5,1)]) ≤ (((2:ℝ)/11)*(starTerm d θ [0,0,0,0,0,0,9,10,11] [(1,1),(4,1)])+((2:ℝ)/33)*(starTerm d θ [0,0,0,0,0,0,7,11,12] [(0,1),(3,1),(5,1)])) := by
  have E : starAngle θ [(0,1),(1,1),(3,1),(4,1),(5,1)] = (starAngle θ [(1,1),(4,1)] + starAngle θ [(0,1),(3,1),(5,1)]) := by
    simp [starAngle] <;> ring
  have H := star_gap_two (1:ℝ) (3:ℝ) (starAngle θ [(1,1),(4,1)]) (starAngle θ [(0,1),(3,1),(5,1)]) (by norm_num) (by norm_num)
  rw [←E] at H
  try simp only [rgap_neg] at H
  norm_num at H
  have B := mul_le_mul_of_nonneg_left H (starProd_nonneg d [0,0,0,0,0,0,7,9,10,11,12])
  have D0 := starProduct_drop d [0,0,0,0,0,0,7,9,10,11,12] [0,0,0,0,0,0,9,10,11] [7,12] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C0 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,7,9,10,11,12]) (starProd d.v [0,0,0,0,0,0,9,10,11]) ((1:ℝ)/2) (4:ℝ) (starAngle θ [(1,1),(4,1)])
    (starProd_nonneg d [0,0,0,0,0,0,7,9,10,11,12]) (starProd_nonneg d [0,0,0,0,0,0,9,10,11]) (by norm_num) (by norm_num) D0
  have D1 := starProduct_drop d [0,0,0,0,0,0,7,9,10,11,12] [0,0,0,0,0,0,7,11,12] [9,10] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C1 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,7,9,10,11,12]) (starProd d.v [0,0,0,0,0,0,7,11,12]) ((1:ℝ)/2) ((4:ℝ)/3) (starAngle θ [(0,1),(3,1),(5,1)])
    (starProd_nonneg d [0,0,0,0,0,0,7,9,10,11,12]) (starProd_nonneg d [0,0,0,0,0,0,7,11,12]) (by norm_num) (by norm_num) D1
  unfold starTerm
  nlinarith only [B,C0,C1]


lemma star_charge_085 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  ((1:ℝ)/2)*(starTerm d θ [0,0,0,0,0,0,7,9,10,11,12] [(0,1),(1,1),(3,1),(4,1),(5,1)]) ≤ (((1:ℝ)/4)*(starTerm d θ [0,0,0,0,0,0,10,11,12] [(1,1),(3,1)])+(1:ℝ)*(starTerm d θ [0,0,0,0,0,0,7,9,10,12] [(0,1),(4,1),(5,1)])) := by
  have E : starAngle θ [(0,1),(1,1),(3,1),(4,1),(5,1)] = (starAngle θ [(1,1),(3,1)] + starAngle θ [(0,1),(4,1),(5,1)]) := by
    simp [starAngle] <;> ring
  have H := star_gap_two (1:ℝ) (1:ℝ) (starAngle θ [(1,1),(3,1)]) (starAngle θ [(0,1),(4,1),(5,1)]) (by norm_num) (by norm_num)
  rw [←E] at H
  try simp only [rgap_neg] at H
  norm_num at H
  have B := mul_le_mul_of_nonneg_left H (starProd_nonneg d [0,0,0,0,0,0,7,9,10,11,12])
  have D0 := starProduct_drop d [0,0,0,0,0,0,7,9,10,11,12] [0,0,0,0,0,0,10,11,12] [7,9] ((1:ℝ)/4)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C0 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,7,9,10,11,12]) (starProd d.v [0,0,0,0,0,0,10,11,12]) ((1:ℝ)/4) (2:ℝ) (starAngle θ [(1,1),(3,1)])
    (starProd_nonneg d [0,0,0,0,0,0,7,9,10,11,12]) (starProd_nonneg d [0,0,0,0,0,0,10,11,12]) (by norm_num) (by norm_num) D0
  have D1 := starProduct_drop d [0,0,0,0,0,0,7,9,10,11,12] [0,0,0,0,0,0,7,9,10,12] [11] (1:ℝ)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C1 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,7,9,10,11,12]) (starProd d.v [0,0,0,0,0,0,7,9,10,12]) (1:ℝ) (2:ℝ) (starAngle θ [(0,1),(4,1),(5,1)])
    (starProd_nonneg d [0,0,0,0,0,0,7,9,10,11,12]) (starProd_nonneg d [0,0,0,0,0,0,7,9,10,12]) (by norm_num) (by norm_num) D1
  unfold starTerm
  nlinarith only [B,C0,C1]


lemma star_charge_090 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  ((1:ℝ)/3)*(starTerm d θ [0,0,0,0,0,0,7,8,10,12] [(0,1),(1,1),(2,1),(5,1)]) ≤ (((1:ℝ)/2)*(starTerm d θ [0,0,0,0,0,0,8,10,12] [(1,1),(2,1)])+((1:ℝ)/4)*(starTerm d θ [0,0,0,0,0,0,7,10,12] [(0,1),(5,1)])) := by
  have E : starAngle θ [(0,1),(1,1),(2,1),(5,1)] = (starAngle θ [(1,1),(2,1)] + starAngle θ [(0,1),(5,1)]) := by
    simp [starAngle] <;> ring
  have H := star_gap_two (1:ℝ) (2:ℝ) (starAngle θ [(1,1),(2,1)]) (starAngle θ [(0,1),(5,1)]) (by norm_num) (by norm_num)
  rw [←E] at H
  try simp only [rgap_neg] at H
  norm_num at H
  have B := mul_le_mul_of_nonneg_left H (starProd_nonneg d [0,0,0,0,0,0,7,8,10,12])
  have D0 := starProduct_drop d [0,0,0,0,0,0,7,8,10,12] [0,0,0,0,0,0,8,10,12] [7] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C0 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,7,8,10,12]) (starProd d.v [0,0,0,0,0,0,8,10,12]) ((1:ℝ)/2) (3:ℝ) (starAngle θ [(1,1),(2,1)])
    (starProd_nonneg d [0,0,0,0,0,0,7,8,10,12]) (starProd_nonneg d [0,0,0,0,0,0,8,10,12]) (by norm_num) (by norm_num) D0
  have D1 := starProduct_drop d [0,0,0,0,0,0,7,8,10,12] [0,0,0,0,0,0,7,10,12] [8] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C1 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,7,8,10,12]) (starProd d.v [0,0,0,0,0,0,7,10,12]) ((1:ℝ)/2) ((3:ℝ)/2) (starAngle θ [(0,1),(5,1)])
    (starProd_nonneg d [0,0,0,0,0,0,7,8,10,12]) (starProd_nonneg d [0,0,0,0,0,0,7,10,12]) (by norm_num) (by norm_num) D1
  unfold starTerm
  nlinarith only [B,C0,C1]


lemma star_charge_091 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  ((2:ℝ)/3)*(starTerm d θ [0,0,0,0,0,0,7,8,10,12] [(0,1),(1,1),(2,1),(5,1)]) ≤ ((1:ℝ)*(starTerm d θ [0,0,0,0,0,0,8,10,12] [(1,1),(2,1),(5,1)])+((1:ℝ)/2)*(starTerm d θ [0,0,0,0,0,0,7,10,12] [(0,1)])) := by
  have E : starAngle θ [(0,1),(1,1),(2,1),(5,1)] = (starAngle θ [(1,1),(2,1),(5,1)] + starAngle θ [(0,1)]) := by
    simp [starAngle] <;> ring
  have H := star_gap_two (1:ℝ) (2:ℝ) (starAngle θ [(1,1),(2,1),(5,1)]) (starAngle θ [(0,1)]) (by norm_num) (by norm_num)
  rw [←E] at H
  try simp only [rgap_neg] at H
  norm_num at H
  have B := mul_le_mul_of_nonneg_left H (starProd_nonneg d [0,0,0,0,0,0,7,8,10,12])
  have D0 := starProduct_drop d [0,0,0,0,0,0,7,8,10,12] [0,0,0,0,0,0,8,10,12] [7] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C0 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,7,8,10,12]) (starProd d.v [0,0,0,0,0,0,8,10,12]) ((1:ℝ)/2) (3:ℝ) (starAngle θ [(1,1),(2,1),(5,1)])
    (starProd_nonneg d [0,0,0,0,0,0,7,8,10,12]) (starProd_nonneg d [0,0,0,0,0,0,8,10,12]) (by norm_num) (by norm_num) D0
  have D1 := starProduct_drop d [0,0,0,0,0,0,7,8,10,12] [0,0,0,0,0,0,7,10,12] [8] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C1 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,7,8,10,12]) (starProd d.v [0,0,0,0,0,0,7,10,12]) ((1:ℝ)/2) ((3:ℝ)/2) (starAngle θ [(0,1)])
    (starProd_nonneg d [0,0,0,0,0,0,7,8,10,12]) (starProd_nonneg d [0,0,0,0,0,0,7,10,12]) (by norm_num) (by norm_num) D1
  unfold starTerm
  nlinarith only [B,C0,C1]


lemma star_charge_100 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  ((3:ℝ)/11)*(starTerm d θ [0,0,0,0,0,0,7,8,10,11] [(0,1),(1,1),(2,1),(3,1)]) ≤ (((6:ℝ)/11)*(starTerm d θ [0,0,0,0,0,0,8,10,11] [(2,1)])+((2:ℝ)/11)*(starTerm d θ [0,0,0,0,0,0,7,10,11] [(0,1),(1,1),(3,1)])) := by
  have E : starAngle θ [(0,1),(1,1),(2,1),(3,1)] = (starAngle θ [(2,1)] + starAngle θ [(0,1),(1,1),(3,1)]) := by
    simp [starAngle] <;> ring
  have H := star_gap_two (1:ℝ) (3:ℝ) (starAngle θ [(2,1)]) (starAngle θ [(0,1),(1,1),(3,1)]) (by norm_num) (by norm_num)
  rw [←E] at H
  try simp only [rgap_neg] at H
  norm_num at H
  have B := mul_le_mul_of_nonneg_left H (starProd_nonneg d [0,0,0,0,0,0,7,8,10,11])
  have D0 := starProduct_drop d [0,0,0,0,0,0,7,8,10,11] [0,0,0,0,0,0,8,10,11] [7] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C0 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,7,8,10,11]) (starProd d.v [0,0,0,0,0,0,8,10,11]) ((1:ℝ)/2) (4:ℝ) (starAngle θ [(2,1)])
    (starProd_nonneg d [0,0,0,0,0,0,7,8,10,11]) (starProd_nonneg d [0,0,0,0,0,0,8,10,11]) (by norm_num) (by norm_num) D0
  have D1 := starProduct_drop d [0,0,0,0,0,0,7,8,10,11] [0,0,0,0,0,0,7,10,11] [8] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C1 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,7,8,10,11]) (starProd d.v [0,0,0,0,0,0,7,10,11]) ((1:ℝ)/2) ((4:ℝ)/3) (starAngle θ [(0,1),(1,1),(3,1)])
    (starProd_nonneg d [0,0,0,0,0,0,7,8,10,11]) (starProd_nonneg d [0,0,0,0,0,0,7,10,11]) (by norm_num) (by norm_num) D1
  unfold starTerm
  nlinarith only [B,C0,C1]


lemma star_charge_101 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  ((8:ℝ)/11)*(starTerm d θ [0,0,0,0,0,0,7,8,10,11] [(0,1),(1,1),(2,1),(3,1)]) ≤ (((8:ℝ)/11)*(starTerm d θ [0,0,0,0,0,0,8,10,11] [(2,1),(3,1)])+((8:ℝ)/11)*(starTerm d θ [0,0,0,0,0,0,7,10,11] [(0,1),(1,1)])) := by
  have E : starAngle θ [(0,1),(1,1),(2,1),(3,1)] = (starAngle θ [(2,1),(3,1)] + starAngle θ [(0,1),(1,1)]) := by
    simp [starAngle] <;> ring
  have H := star_gap_two (1:ℝ) (1:ℝ) (starAngle θ [(2,1),(3,1)]) (starAngle θ [(0,1),(1,1)]) (by norm_num) (by norm_num)
  rw [←E] at H
  try simp only [rgap_neg] at H
  norm_num at H
  have B := mul_le_mul_of_nonneg_left H (starProd_nonneg d [0,0,0,0,0,0,7,8,10,11])
  have D0 := starProduct_drop d [0,0,0,0,0,0,7,8,10,11] [0,0,0,0,0,0,8,10,11] [7] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C0 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,7,8,10,11]) (starProd d.v [0,0,0,0,0,0,8,10,11]) ((1:ℝ)/2) (2:ℝ) (starAngle θ [(2,1),(3,1)])
    (starProd_nonneg d [0,0,0,0,0,0,7,8,10,11]) (starProd_nonneg d [0,0,0,0,0,0,8,10,11]) (by norm_num) (by norm_num) D0
  have D1 := starProduct_drop d [0,0,0,0,0,0,7,8,10,11] [0,0,0,0,0,0,7,10,11] [8] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C1 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,7,8,10,11]) (starProd d.v [0,0,0,0,0,0,7,10,11]) ((1:ℝ)/2) (2:ℝ) (starAngle θ [(0,1),(1,1)])
    (starProd_nonneg d [0,0,0,0,0,0,7,8,10,11]) (starProd_nonneg d [0,0,0,0,0,0,7,10,11]) (by norm_num) (by norm_num) D1
  unfold starTerm
  nlinarith only [B,C0,C1]


lemma star_charge_105 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  (1:ℝ)*(starTerm d θ [0,0,0,0,0,0,7,8,10,11,12] [(0,1),(1,1),(2,1),(3,1),(5,1)]) ≤ (((2:ℝ)/3)*(starTerm d θ [0,0,0,0,0,0,8,10,11,12] [(1,1),(2,1),(3,1),(5,1)])+(2:ℝ)*(starTerm d θ [0,0,0,0,0,0,7,10,11] [(0,1)])) := by
  have E : starAngle θ [(0,1),(1,1),(2,1),(3,1),(5,1)] = (starAngle θ [(1,1),(2,1),(3,1),(5,1)] + starAngle θ [(0,1)]) := by
    simp [starAngle] <;> ring
  have H := star_gap_two (1:ℝ) ((1:ℝ)/3) (starAngle θ [(1,1),(2,1),(3,1),(5,1)]) (starAngle θ [(0,1)]) (by norm_num) (by norm_num)
  rw [←E] at H
  try simp only [rgap_neg] at H
  norm_num at H
  have B := mul_le_mul_of_nonneg_left H (starProd_nonneg d [0,0,0,0,0,0,7,8,10,11,12])
  have D0 := starProduct_drop d [0,0,0,0,0,0,7,8,10,11,12] [0,0,0,0,0,0,8,10,11,12] [7] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C0 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,7,8,10,11,12]) (starProd d.v [0,0,0,0,0,0,8,10,11,12]) ((1:ℝ)/2) ((4:ℝ)/3) (starAngle θ [(1,1),(2,1),(3,1),(5,1)])
    (starProd_nonneg d [0,0,0,0,0,0,7,8,10,11,12]) (starProd_nonneg d [0,0,0,0,0,0,8,10,11,12]) (by norm_num) (by norm_num) D0
  have D1 := starProduct_drop d [0,0,0,0,0,0,7,8,10,11,12] [0,0,0,0,0,0,7,10,11] [8,12] ((1:ℝ)/2)
    (by simp only [starProd]; ring) (by norm_num [starProd, starCap])
  have C1 := star_scaled_charge (starProd d.v [0,0,0,0,0,0,7,8,10,11,12]) (starProd d.v [0,0,0,0,0,0,7,10,11]) ((1:ℝ)/2) (4:ℝ) (starAngle θ [(0,1)])
    (starProd_nonneg d [0,0,0,0,0,0,7,8,10,11,12]) (starProd_nonneg d [0,0,0,0,0,0,7,10,11]) (by norm_num) (by norm_num) D1
  unfold starTerm
  nlinarith only [B,C0,C1]


def starComponentPos01 : List StarTermRow := [(4,[0,0,0,0,0,0,10,11,12],[(5,1)]),(3,[0,0,0,0,0,0,9,11,12],[(4,1)]),(1,[0,0,0,0,0,0,9,11,12],[(4,1),(5,1)]),(2,[0,0,0,0,0,0,10,11,12],[(3,1),(5,1)]),(1,[0,0,0,0,0,0,9,11,12],[(3,1),(4,1)]),(3,[0,0,0,0,0,0,9,10,11],[(3,1),(4,1)]),(3,[0,0,0,0,0,0,8,10,11],[(2,1)]),(6,[0,0,0,0,0,0,8,10,11,12],[(2,1)]),(1,[0,0,0,0,0,0,8,11,12],[(2,1),(5,1)]),(1,[0,0,0,0,0,0,8,10,11],[(2,1),(3,1)]),(2,[0,0,0,0,0,0,8,10,11,12],[(2,1),(3,1)]),(1,[0,0,0,0,0,0,8,11,12],[(2,1),(3,1),(5,1)]),(4,[0,0,0,0,0,0,10,11,12],[(1,1)]),(1,[0,0,0,0,0,0,9,10,12],[(1,1),(4,1)]),(1,[0,0,0,0,0,0,9,10,11],[(1,1),(4,1)]),(2,[0,0,0,0,0,0,10,11,12],[(1,1),(3,1)]),(1,[0,0,0,0,0,0,9,10,11],[(1,1),(3,1),(4,1)]),(1,[0,0,0,0,0,0,9,10,11,12],[(1,1),(3,1),(4,1),(5,1)]),(1,[0,0,0,0,0,0,8,9,10],[(1,1),(2,1),(4,1)]),(1,[0,0,0,0,0,0,7,9,10,12],[(0,1),(4,1),(5,1)]),(1,[0,0,0,0,0,0,7,11,12],[(0,1),(3,1)]),(1,[0,0,0,0,0,0,7,11,12],[(0,1),(3,1),(5,1)]),(3,[0,0,0,0,0,0,7,10,11],[(0,1),(1,1)]),(1,[0,0,0,0,0,0,7,10,11],[(0,1),(1,1),(3,1)])]
def starComponentNeg01 : List StarTermRow := [(2,[0,0,0,0,0,0,9,10,11,12],[(3,1),(4,1),(5,1)]),(1,[0,0,0,0,0,0,8,9,11,12],[(2,1),(3,1),(4,1),(5,1)]),(1,[0,0,0,0,0,0,10,11,12],[(1,1),(3,1),(5,1)]),(2,[0,0,0,0,0,0,8,10,11,12],[(1,1),(2,1),(3,1)]),(1,[0,0,0,0,0,0,8,9,10,11],[(1,1),(2,1),(3,1),(4,1)]),(1,[0,0,0,0,0,0,8,9,10,11,12],[(1,1),(2,1),(3,1),(4,1),(5,1)]),(1,[0,0,0,0,0,0,7,9,11,12],[(0,1),(3,1),(4,1),(5,1)]),(1,[0,0,0,0,0,0,7,9,10,11,12],[(0,1),(1,1),(3,1),(4,1),(5,1)]),(1,[0,0,0,0,0,0,7,8,10,11],[(0,1),(1,1),(2,1),(3,1)])]

lemma star_component_01 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  starTermsSum d θ starComponentNeg01 ≤ starTermsSum d θ starComponentPos01 := by
  have H1 := star_charge_001 d θ
  have H2 := star_charge_002 d θ
  have H14 := star_charge_014 d θ
  have H15 := star_charge_015 d θ
  have H21 := star_charge_021 d θ
  have H22 := star_charge_022 d θ
  have H25 := star_charge_025 d θ
  have H26 := star_charge_026 d θ
  have H39 := star_charge_039 d θ
  have H40 := star_charge_040 d θ
  have H47 := star_charge_047 d θ
  have H48 := star_charge_048 d θ
  have H55 := star_charge_055 d θ
  have H56 := star_charge_056 d θ
  have H83 := star_charge_083 d θ
  have H84 := star_charge_084 d θ
  have H85 := star_charge_085 d θ
  have H100 := star_charge_100 d θ
  have H101 := star_charge_101 d θ
  have HP31 := starTerm_nonneg d θ [0,0,0,0,0,0,10,11,12] [(5,1)]
  have HP173 := starTerm_nonneg d θ [0,0,0,0,0,0,9,11,12] [(4,1)]
  have HP267 := starTerm_nonneg d θ [0,0,0,0,0,0,9,11,12] [(4,1),(5,1)]
  have HP391 := starTerm_nonneg d θ [0,0,0,0,0,0,9,10,11] [(3,1),(4,1)]
  have HP543 := starTerm_nonneg d θ [0,0,0,0,0,0,8,10,11] [(2,1)]
  have HP544 := starTerm_nonneg d θ [0,0,0,0,0,0,8,10,11,12] [(2,1)]
  have HP624 := starTerm_nonneg d θ [0,0,0,0,0,0,8,11,12] [(2,1),(5,1)]
  have HP663 := starTerm_nonneg d θ [0,0,0,0,0,0,8,10,11,12] [(2,1),(3,1)]
  have HP744 := starTerm_nonneg d θ [0,0,0,0,0,0,10,11,12] [(1,1)]
  have HP821 := starTerm_nonneg d θ [0,0,0,0,0,0,9,10,11] [(1,1),(3,1),(4,1)]
  have HP1174 := starTerm_nonneg d θ [0,0,0,0,0,0,7,11,12] [(0,1),(3,1)]
  have HP1229 := starTerm_nonneg d θ [0,0,0,0,0,0,7,10,11] [(0,1),(1,1)]
  norm_num [starComponentPos01,starComponentNeg01,starTermsSum]
  linarith only [H1,H2,H14,H15,H21,H22,H25,H26,H39,H40,H47,H48,H55,H56,H83,H84,H85,H100,H101,HP31,HP173,HP267,HP391,HP543,HP544,HP624,HP663,HP744,HP821,HP1174,HP1229]


def starComponentPos02 : List StarTermRow := [(1,[0,0,0,0,0,0,3,11,12],[(5,1)]),(1,[0,0,0,0,0,0,3,9,12],[(4,1),(5,1)]),(1,[0,0,0,0,0,0,3,9,11,12],[(4,1),(5,1)]),(3,[0,0,0,0,0,0,3,11,12],[(3,1)]),(2,[0,0,0,0,0,0,3,9,11],[(3,1),(4,1)])]
def starComponentNeg02 : List StarTermRow := [(1,[0,0,0,0,0,0,3,9,11,12],[(3,1),(4,1),(5,1)])]

lemma star_component_02 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  starTermsSum d θ starComponentNeg02 ≤ starTermsSum d θ starComponentPos02 := by
  have H3 := star_charge_003 d θ
  have H4 := star_charge_004 d θ
  have H5 := star_charge_005 d θ
  have HP41 := starTerm_nonneg d θ [0,0,0,0,0,0,3,11,12] [(5,1)]
  have HP330 := starTerm_nonneg d θ [0,0,0,0,0,0,3,11,12] [(3,1)]
  have HP393 := starTerm_nonneg d θ [0,0,0,0,0,0,3,9,11] [(3,1),(4,1)]
  norm_num [starComponentPos02,starComponentNeg02,starTermsSum]
  linarith only [H3,H4,H5,HP41,HP330,HP393]



def starComponentPos03 : List StarTermRow := [(3,[0,0,0,0,0,0,2,9,11],[(4,1)]),(1,[0,0,0,0,0,0,2,11,12],[(3,1),(5,1)])]
def starComponentNeg03 : List StarTermRow := [(1,[0,0,0,0,0,0,2,9,11,12],[(3,1),(4,1),(5,1)])]

lemma star_component_03 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  starTermsSum d θ starComponentNeg03 ≤ starTermsSum d θ starComponentPos03 := by
  have H6 := star_charge_006 d θ
  have HP198 := starTerm_nonneg d θ [0,0,0,0,0,0,2,9,11] [(4,1)]
  norm_num [starComponentPos03,starComponentNeg03,starTermsSum]
  linarith only [H6,HP198]



def starComponentPos10 : List StarTermRow := [(3,[0,0,0,0,0,0,6,10,11],[(3,1)]),(3,[0,0,0,0,0,0,6,8,10],[(2,1)]),(1,[0,0,0,0,0,0,6,10,11],[(1,1),(3,1)]),(1,[0,0,0,0,0,0,6,8,10,11],[(1,1),(2,1)])]
def starComponentNeg10 : List StarTermRow := [(1,[0,0,0,0,0,0,6,8,10,11],[(1,1),(2,1),(3,1)])]

lemma star_component_10 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  starTermsSum d θ starComponentNeg10 ≤ starTermsSum d θ starComponentPos10 := by
  have H27 := star_charge_027 d θ
  have H28 := star_charge_028 d θ
  have HP327 := starTerm_nonneg d θ [0,0,0,0,0,0,6,10,11] [(3,1)]
  have HP550 := starTerm_nonneg d θ [0,0,0,0,0,0,6,8,10] [(2,1)]
  have HP842 := starTerm_nonneg d θ [0,0,0,0,0,0,6,8,10,11] [(1,1),(2,1)]
  norm_num [starComponentPos10,starComponentNeg10,starTermsSum]
  linarith only [H27,H28,HP327,HP550,HP842]



def starComponentPos11 : List StarTermRow := [(1,[0,0,0,0,0,0,1,10,11],[(3,1)]),(2,[0,0,0,0,0,0,1,8,10],[(2,1)]),(1,[0,0,0,0,0,0,1,8,10,11],[(2,1),(3,1)]),(3,[0,0,0,0,0,0,1,10,11],[(1,1)]),(1,[0,0,0,0,0,0,1,10,11],[(1,1),(3,1)]),(2,[0,0,0,0,0,0,1,8,10],[(1,1),(2,1)])]
def starComponentNeg11 : List StarTermRow := [(1,[0,0,0,0,0,0,1,8,10,11],[(1,1),(2,1),(3,1)])]

lemma star_component_11 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  starTermsSum d θ starComponentNeg11 ≤ starTermsSum d θ starComponentPos11 := by
  have H29 := star_charge_029 d θ
  have H30 := star_charge_030 d θ
  have H31 := star_charge_031 d θ
  have HP346 := starTerm_nonneg d θ [0,0,0,0,0,0,1,10,11] [(3,1)]
  have HP762 := starTerm_nonneg d θ [0,0,0,0,0,0,1,10,11] [(1,1)]
  have HP817 := starTerm_nonneg d θ [0,0,0,0,0,0,1,10,11] [(1,1),(3,1)]
  have HP845 := starTerm_nonneg d θ [0,0,0,0,0,0,1,8,10] [(1,1),(2,1)]
  norm_num [starComponentPos11,starComponentNeg11,starTermsSum]
  linarith only [H29,H30,H31,HP346,HP762,HP817,HP845]



def starComponentPos19 : List StarTermRow := [(2,[0,0,0,0,0,0,10,11,12],[(1,1),(5,1)]),(6,[0,0,0,0,0,0,7,10,11,12],[(0,1)])]
def starComponentNeg19 : List StarTermRow := [(2,[0,0,0,0,0,0,7,10,11,12],[(0,1),(1,1),(5,1)])]

lemma star_component_19 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  starTermsSum d θ starComponentNeg19 ≤ starTermsSum d θ starComponentPos19 := by
  have H66 := star_charge_066 d θ
  have HP1028 := starTerm_nonneg d θ [0,0,0,0,0,0,7,10,11,12] [(0,1)]
  norm_num [starComponentPos19,starComponentNeg19,starTermsSum]
  linarith only [H66,HP1028]



def starComponentPos20 : List StarTermRow := [(1,[0,0,0,0,0,0,5,10,12],[(1,1)]),(1,[0,0,0,0,0,0,5,10,12],[(1,1),(5,1)]),(2,[0,0,0,0,0,0,5,7,12],[(0,1)]),(2,[0,0,0,0,0,0,5,7,12],[(0,1),(5,1)]),(1,[0,0,0,0,0,0,5,7,10,12],[(0,1),(5,1)])]
def starComponentNeg20 : List StarTermRow := [(1,[0,0,0,0,0,0,5,7,10,12],[(0,1),(1,1),(5,1)])]

lemma star_component_20 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  starTermsSum d θ starComponentNeg20 ≤ starTermsSum d θ starComponentPos20 := by
  have H67 := star_charge_067 d θ
  have H68 := star_charge_068 d θ
  have H69 := star_charge_069 d θ
  have HP748 := starTerm_nonneg d θ [0,0,0,0,0,0,5,10,12] [(1,1)]
  have HP1035 := starTerm_nonneg d θ [0,0,0,0,0,0,5,7,12] [(0,1)]
  have HP1118 := starTerm_nonneg d θ [0,0,0,0,0,0,5,7,12] [(0,1),(5,1)]
  norm_num [starComponentPos20,starComponentNeg20,starTermsSum]
  linarith only [H67,H68,H69,HP748,HP1035,HP1118]



def starComponentPos21 : List StarTermRow := [(1,[0,0,0,0,0,0,4,10,12],[(5,1)]),(2,[0,0,0,0,0,0,4,7,10],[(0,1),(1,1)])]
def starComponentNeg21 : List StarTermRow := [(1,[0,0,0,0,0,0,4,7,10,12],[(0,1),(1,1),(5,1)])]

lemma star_component_21 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  starTermsSum d θ starComponentNeg21 ≤ starTermsSum d θ starComponentPos21 := by
  have H70 := star_charge_070 d θ
  norm_num [starComponentPos21,starComponentNeg21,starTermsSum]
  linarith only [H70]



def starComponentPos25 : List StarTermRow := [(1,[0,0,0,0,0,0,9,10,12],[(1,1),(4,1),(5,1)]),(3,[0,0,0,0,0,0,8,10,12],[(1,1),(2,1)]),(1,[0,0,0,0,0,0,8,10,12],[(1,1),(2,1),(5,1)]),(3,[0,0,0,0,0,0,7,10,12],[(0,1)]),(1,[0,0,0,0,0,0,7,10,12],[(0,1),(5,1)])]
def starComponentNeg25 : List StarTermRow := [(1,[0,0,0,0,0,0,7,9,10,12],[(0,1),(1,1),(4,1),(5,1)]),(1,[0,0,0,0,0,0,7,8,10,12],[(0,1),(1,1),(2,1),(5,1)])]

lemma star_component_25 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  starTermsSum d θ starComponentNeg25 ≤ starTermsSum d θ starComponentPos25 := by
  have H80 := star_charge_080 d θ
  have H90 := star_charge_090 d θ
  have H91 := star_charge_091 d θ
  have HP811 := starTerm_nonneg d θ [0,0,0,0,0,0,9,10,12] [(1,1),(4,1),(5,1)]
  have HP837 := starTerm_nonneg d θ [0,0,0,0,0,0,8,10,12] [(1,1),(2,1)]
  have HP1025 := starTerm_nonneg d θ [0,0,0,0,0,0,7,10,12] [(0,1)]
  have HP1116 := starTerm_nonneg d θ [0,0,0,0,0,0,7,10,12] [(0,1),(5,1)]
  norm_num [starComponentPos25,starComponentNeg25,starTermsSum]
  linarith only [H80,H90,H91,HP811,HP837,HP1025,HP1116]



def starComponentPos30 : List StarTermRow := [(1,[0,0,0,0,0,0,8,10,11,12],[(1,1),(2,1),(3,1),(5,1)]),(5,[0,0,0,0,0,0,7,10,11],[(0,1)])]
def starComponentNeg30 : List StarTermRow := [(1,[0,0,0,0,0,0,7,8,10,11,12],[(0,1),(1,1),(2,1),(3,1),(5,1)])]

lemma star_component_30 (d : StarScalarData) (θ : Fin 6 → ℝ) :
  starTermsSum d θ starComponentNeg30 ≤ starTermsSum d θ starComponentPos30 := by
  have H105 := star_charge_105 d θ
  have HP870 := starTerm_nonneg d θ [0,0,0,0,0,0,8,10,11,12] [(1,1),(2,1),(3,1),(5,1)]
  have HP1026 := starTerm_nonneg d θ [0,0,0,0,0,0,7,10,11] [(0,1)]
  norm_num [starComponentPos30,starComponentNeg30,starTermsSum]
  linarith only [H105,HP870,HP1026]



end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators

noncomputable def starWheelHighLocal012345Matrix (v : Fin 16→ℝ) (φ : Fin 6→ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
    !![1+(v 1:ℂ)+(v 12:ℂ), 1-(v 7:ℂ)*phase (φ 0), 0, 0, 0, (v 12:ℂ)*phase (-(φ 5));
    1-(v 7:ℂ)*phase (-(φ 0)), 1+(v 2:ℂ)+(v 10:ℂ), (v 10:ℂ)*phase (φ 1), 0, 0, 0;
    0, (v 10:ℂ)*phase (-(φ 1)), 1+(v 3:ℂ)+(v 10:ℂ), 1-(v 8:ℂ)*phase (φ 2), 0, 0;
    0, 0, 1-(v 8:ℂ)*phase (-(φ 2)), 1+(v 4:ℂ)+(v 11:ℂ), (v 11:ℂ)*phase (φ 3), 0;
    0, 0, 0, (v 11:ℂ)*phase (-(φ 3)), 1+(v 5:ℂ)+(v 11:ℂ), 1-(v 9:ℂ)*phase (φ 4);
    (v 12:ℂ)*phase (φ 5), 0, 0, 0, 1-(v 9:ℂ)*phase (-(φ 4)), 1+(v 6:ℂ)+(v 12:ℂ)]
lemma starWheelHighLocal012345Matrix_eq (v : Fin 16→ℝ) (φ : Fin 6→ℝ) :
    (starWheelSeven v φ).submatrix (![0,1,2,3,4,5]:Fin 6→Fin 7) (![0,1,2,3,4,5]:Fin 6→Fin 7)=starWheelHighLocal012345Matrix v φ := by
  rw [starWheelSeven_eq_explicit]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators

noncomputable def starWheelHighLocal012346Matrix (v : Fin 16→ℝ) (φ : Fin 6→ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
    !![1+(v 1:ℂ)+(v 12:ℂ), 1-(v 7:ℂ)*phase (φ 0), 0, 0, 0, 1;
    1-(v 7:ℂ)*phase (-(φ 0)), 1+(v 2:ℂ)+(v 10:ℂ), (v 10:ℂ)*phase (φ 1), 0, 0, 1;
    0, (v 10:ℂ)*phase (-(φ 1)), 1+(v 3:ℂ)+(v 10:ℂ), 1-(v 8:ℂ)*phase (φ 2), 0, 1;
    0, 0, 1-(v 8:ℂ)*phase (-(φ 2)), 1+(v 4:ℂ)+(v 11:ℂ), (v 11:ℂ)*phase (φ 3), 1;
    0, 0, 0, (v 11:ℂ)*phase (-(φ 3)), 1+(v 5:ℂ)+(v 11:ℂ), 1;
    1, 1, 1, 1, 1, 3]
lemma starWheelHighLocal012346Matrix_eq (v : Fin 16→ℝ) (φ : Fin 6→ℝ) :
    (starWheelSeven v φ).submatrix (![0,1,2,3,4,6]:Fin 6→Fin 7) (![0,1,2,3,4,6]:Fin 6→Fin 7)=starWheelHighLocal012346Matrix v φ := by
  rw [starWheelSeven_eq_explicit]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators

noncomputable def starWheelHighLocal012356Matrix (v : Fin 16→ℝ) (φ : Fin 6→ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
    !![1+(v 1:ℂ)+(v 12:ℂ), 1-(v 7:ℂ)*phase (φ 0), 0, 0, (v 12:ℂ)*phase (-(φ 5)), 1;
    1-(v 7:ℂ)*phase (-(φ 0)), 1+(v 2:ℂ)+(v 10:ℂ), (v 10:ℂ)*phase (φ 1), 0, 0, 1;
    0, (v 10:ℂ)*phase (-(φ 1)), 1+(v 3:ℂ)+(v 10:ℂ), 1-(v 8:ℂ)*phase (φ 2), 0, 1;
    0, 0, 1-(v 8:ℂ)*phase (-(φ 2)), 1+(v 4:ℂ)+(v 11:ℂ), 0, 1;
    (v 12:ℂ)*phase (φ 5), 0, 0, 0, 1+(v 6:ℂ)+(v 12:ℂ), 1;
    1, 1, 1, 1, 1, 3]
lemma starWheelHighLocal012356Matrix_eq (v : Fin 16→ℝ) (φ : Fin 6→ℝ) :
    (starWheelSeven v φ).submatrix (![0,1,2,3,5,6]:Fin 6→Fin 7) (![0,1,2,3,5,6]:Fin 6→Fin 7)=starWheelHighLocal012356Matrix v φ := by
  rw [starWheelSeven_eq_explicit]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators

noncomputable def starWheelHighLocal012456Matrix (v : Fin 16→ℝ) (φ : Fin 6→ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
    !![1+(v 1:ℂ)+(v 12:ℂ), 1-(v 7:ℂ)*phase (φ 0), 0, 0, (v 12:ℂ)*phase (-(φ 5)), 1;
    1-(v 7:ℂ)*phase (-(φ 0)), 1+(v 2:ℂ)+(v 10:ℂ), (v 10:ℂ)*phase (φ 1), 0, 0, 1;
    0, (v 10:ℂ)*phase (-(φ 1)), 1+(v 3:ℂ)+(v 10:ℂ), 0, 0, 1;
    0, 0, 0, 1+(v 5:ℂ)+(v 11:ℂ), 1-(v 9:ℂ)*phase (φ 4), 1;
    (v 12:ℂ)*phase (φ 5), 0, 0, 1-(v 9:ℂ)*phase (-(φ 4)), 1+(v 6:ℂ)+(v 12:ℂ), 1;
    1, 1, 1, 1, 1, 3]
lemma starWheelHighLocal012456Matrix_eq (v : Fin 16→ℝ) (φ : Fin 6→ℝ) :
    (starWheelSeven v φ).submatrix (![0,1,2,4,5,6]:Fin 6→Fin 7) (![0,1,2,4,5,6]:Fin 6→Fin 7)=starWheelHighLocal012456Matrix v φ := by
  rw [starWheelSeven_eq_explicit]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators

noncomputable def starWheelHighLocal013456Matrix (v : Fin 16→ℝ) (φ : Fin 6→ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
    !![1+(v 1:ℂ)+(v 12:ℂ), 1-(v 7:ℂ)*phase (φ 0), 0, 0, (v 12:ℂ)*phase (-(φ 5)), 1;
    1-(v 7:ℂ)*phase (-(φ 0)), 1+(v 2:ℂ)+(v 10:ℂ), 0, 0, 0, 1;
    0, 0, 1+(v 4:ℂ)+(v 11:ℂ), (v 11:ℂ)*phase (φ 3), 0, 1;
    0, 0, (v 11:ℂ)*phase (-(φ 3)), 1+(v 5:ℂ)+(v 11:ℂ), 1-(v 9:ℂ)*phase (φ 4), 1;
    (v 12:ℂ)*phase (φ 5), 0, 0, 1-(v 9:ℂ)*phase (-(φ 4)), 1+(v 6:ℂ)+(v 12:ℂ), 1;
    1, 1, 1, 1, 1, 3]
lemma starWheelHighLocal013456Matrix_eq (v : Fin 16→ℝ) (φ : Fin 6→ℝ) :
    (starWheelSeven v φ).submatrix (![0,1,3,4,5,6]:Fin 6→Fin 7) (![0,1,3,4,5,6]:Fin 6→Fin 7)=starWheelHighLocal013456Matrix v φ := by
  rw [starWheelSeven_eq_explicit]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators

noncomputable def starWheelHighLocal023456Matrix (v : Fin 16→ℝ) (φ : Fin 6→ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
    !![1+(v 1:ℂ)+(v 12:ℂ), 0, 0, 0, (v 12:ℂ)*phase (-(φ 5)), 1;
    0, 1+(v 3:ℂ)+(v 10:ℂ), 1-(v 8:ℂ)*phase (φ 2), 0, 0, 1;
    0, 1-(v 8:ℂ)*phase (-(φ 2)), 1+(v 4:ℂ)+(v 11:ℂ), (v 11:ℂ)*phase (φ 3), 0, 1;
    0, 0, (v 11:ℂ)*phase (-(φ 3)), 1+(v 5:ℂ)+(v 11:ℂ), 1-(v 9:ℂ)*phase (φ 4), 1;
    (v 12:ℂ)*phase (φ 5), 0, 0, 1-(v 9:ℂ)*phase (-(φ 4)), 1+(v 6:ℂ)+(v 12:ℂ), 1;
    1, 1, 1, 1, 1, 3]
lemma starWheelHighLocal023456Matrix_eq (v : Fin 16→ℝ) (φ : Fin 6→ℝ) :
    (starWheelSeven v φ).submatrix (![0,2,3,4,5,6]:Fin 6→Fin 7) (![0,2,3,4,5,6]:Fin 6→Fin 7)=starWheelHighLocal023456Matrix v φ := by
  rw [starWheelSeven_eq_explicit]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators

noncomputable def starWheelHighLocal123456Matrix (v : Fin 16→ℝ) (φ : Fin 6→ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
    !![1+(v 2:ℂ)+(v 10:ℂ), (v 10:ℂ)*phase (φ 1), 0, 0, 0, 1;
    (v 10:ℂ)*phase (-(φ 1)), 1+(v 3:ℂ)+(v 10:ℂ), 1-(v 8:ℂ)*phase (φ 2), 0, 0, 1;
    0, 1-(v 8:ℂ)*phase (-(φ 2)), 1+(v 4:ℂ)+(v 11:ℂ), (v 11:ℂ)*phase (φ 3), 0, 1;
    0, 0, (v 11:ℂ)*phase (-(φ 3)), 1+(v 5:ℂ)+(v 11:ℂ), 1-(v 9:ℂ)*phase (φ 4), 1;
    0, 0, 0, 1-(v 9:ℂ)*phase (-(φ 4)), 1+(v 6:ℂ)+(v 12:ℂ), 1;
    1, 1, 1, 1, 1, 3]
lemma starWheelHighLocal123456Matrix_eq (v : Fin 16→ℝ) (φ : Fin 6→ℝ) :
    (starWheelSeven v φ).submatrix (![1,2,3,4,5,6]:Fin 6→Fin 7) (![1,2,3,4,5,6]:Fin 6→Fin 7)=starWheelHighLocal123456Matrix v φ := by
  rw [starWheelSeven_eq_explicit]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Matrix Polynomial
open scoped Matrix BigOperators
lemma starWheelHighPrincipal012345 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  ((starWheelSeven v θ).submatrix (Subtype.val : ({0,1,2,3,4,5}:Finset (Fin 7))→Fin 7) (Subtype.val : ({0,1,2,3,4,5}:Finset (Fin 7))→Fin 7)).det=(starWheelHighLocal012345Matrix v θ).det := by
  let f : Fin 6→Fin 7 := ![0,1,2,3,4,5]
  let e : Fin 6≃({0,1,2,3,4,5}:Finset (Fin 7)) := Equiv.ofBijective (fun i=>⟨f i, by fin_cases i <;> decide⟩) (by decide)
  rw [←Matrix.det_submatrix_equiv_self e]
  change ((starWheelSeven v θ).submatrix f f).det=_
  rw [starWheelHighLocal012345Matrix_eq]
lemma starWheelHighPrincipal012346 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  ((starWheelSeven v θ).submatrix (Subtype.val : ({0,1,2,3,4,6}:Finset (Fin 7))→Fin 7) (Subtype.val : ({0,1,2,3,4,6}:Finset (Fin 7))→Fin 7)).det=(starWheelHighLocal012346Matrix v θ).det := by
  let f : Fin 6→Fin 7 := ![0,1,2,3,4,6]
  let e : Fin 6≃({0,1,2,3,4,6}:Finset (Fin 7)) := Equiv.ofBijective (fun i=>⟨f i, by fin_cases i <;> decide⟩) (by decide)
  rw [←Matrix.det_submatrix_equiv_self e]
  change ((starWheelSeven v θ).submatrix f f).det=_
  rw [starWheelHighLocal012346Matrix_eq]
lemma starWheelHighPrincipal012356 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  ((starWheelSeven v θ).submatrix (Subtype.val : ({0,1,2,3,5,6}:Finset (Fin 7))→Fin 7) (Subtype.val : ({0,1,2,3,5,6}:Finset (Fin 7))→Fin 7)).det=(starWheelHighLocal012356Matrix v θ).det := by
  let f : Fin 6→Fin 7 := ![0,1,2,3,5,6]
  let e : Fin 6≃({0,1,2,3,5,6}:Finset (Fin 7)) := Equiv.ofBijective (fun i=>⟨f i, by fin_cases i <;> decide⟩) (by decide)
  rw [←Matrix.det_submatrix_equiv_self e]
  change ((starWheelSeven v θ).submatrix f f).det=_
  rw [starWheelHighLocal012356Matrix_eq]
lemma starWheelHighPrincipal012456 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  ((starWheelSeven v θ).submatrix (Subtype.val : ({0,1,2,4,5,6}:Finset (Fin 7))→Fin 7) (Subtype.val : ({0,1,2,4,5,6}:Finset (Fin 7))→Fin 7)).det=(starWheelHighLocal012456Matrix v θ).det := by
  let f : Fin 6→Fin 7 := ![0,1,2,4,5,6]
  let e : Fin 6≃({0,1,2,4,5,6}:Finset (Fin 7)) := Equiv.ofBijective (fun i=>⟨f i, by fin_cases i <;> decide⟩) (by decide)
  rw [←Matrix.det_submatrix_equiv_self e]
  change ((starWheelSeven v θ).submatrix f f).det=_
  rw [starWheelHighLocal012456Matrix_eq]
lemma starWheelHighPrincipal013456 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  ((starWheelSeven v θ).submatrix (Subtype.val : ({0,1,3,4,5,6}:Finset (Fin 7))→Fin 7) (Subtype.val : ({0,1,3,4,5,6}:Finset (Fin 7))→Fin 7)).det=(starWheelHighLocal013456Matrix v θ).det := by
  let f : Fin 6→Fin 7 := ![0,1,3,4,5,6]
  let e : Fin 6≃({0,1,3,4,5,6}:Finset (Fin 7)) := Equiv.ofBijective (fun i=>⟨f i, by fin_cases i <;> decide⟩) (by decide)
  rw [←Matrix.det_submatrix_equiv_self e]
  change ((starWheelSeven v θ).submatrix f f).det=_
  rw [starWheelHighLocal013456Matrix_eq]
lemma starWheelHighPrincipal023456 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  ((starWheelSeven v θ).submatrix (Subtype.val : ({0,2,3,4,5,6}:Finset (Fin 7))→Fin 7) (Subtype.val : ({0,2,3,4,5,6}:Finset (Fin 7))→Fin 7)).det=(starWheelHighLocal023456Matrix v θ).det := by
  let f : Fin 6→Fin 7 := ![0,2,3,4,5,6]
  let e : Fin 6≃({0,2,3,4,5,6}:Finset (Fin 7)) := Equiv.ofBijective (fun i=>⟨f i, by fin_cases i <;> decide⟩) (by decide)
  rw [←Matrix.det_submatrix_equiv_self e]
  change ((starWheelSeven v θ).submatrix f f).det=_
  rw [starWheelHighLocal023456Matrix_eq]
lemma starWheelHighPrincipal123456 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  ((starWheelSeven v θ).submatrix (Subtype.val : ({1,2,3,4,5,6}:Finset (Fin 7))→Fin 7) (Subtype.val : ({1,2,3,4,5,6}:Finset (Fin 7))→Fin 7)).det=(starWheelHighLocal123456Matrix v θ).det := by
  let f : Fin 6→Fin 7 := ![1,2,3,4,5,6]
  let e : Fin 6≃({1,2,3,4,5,6}:Finset (Fin 7)) := Equiv.ofBijective (fun i=>⟨f i, by fin_cases i <;> decide⟩) (by decide)
  rw [←Matrix.det_submatrix_equiv_self e]
  change ((starWheelSeven v θ).submatrix f f).det=_
  rw [starWheelHighLocal123456Matrix_eq]
theorem starWheelHighPrincipalGap6 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  (starDegreeGap v θ).coeff 6 = ((starWheelHighLocal012345Matrix v 0).det-(starWheelHighLocal012345Matrix v θ).det) + ((starWheelHighLocal012346Matrix v 0).det-(starWheelHighLocal012346Matrix v θ).det) + ((starWheelHighLocal012356Matrix v 0).det-(starWheelHighLocal012356Matrix v θ).det) + ((starWheelHighLocal012456Matrix v 0).det-(starWheelHighLocal012456Matrix v θ).det) + ((starWheelHighLocal013456Matrix v 0).det-(starWheelHighLocal013456Matrix v θ).det) + ((starWheelHighLocal023456Matrix v 0).det-(starWheelHighLocal023456Matrix v θ).det) + ((starWheelHighLocal123456Matrix v 0).det-(starWheelHighLocal123456Matrix v θ).det) := by
  rw [←starWheelBorder_original_gap,Polynomial.coeff_sub,starWheelBorder_coeff_principal,starWheelBorder_coeff_principal,←Finset.sum_sub_distrib]
  have E : (Finset.univ : Finset (Fin 7)).powersetCard 6 = {{0,1,2,3,4,5},{0,1,2,3,4,6},{0,1,2,3,5,6},{0,1,2,4,5,6},{0,1,3,4,5,6},{0,2,3,4,5,6},{1,2,3,4,5,6}} := by decide
  rw [E]
  have h0 : ({0,1,2,3,4,5}:Finset (Fin 7)) ∉ ({{0,1,2,3,4,6},{0,1,2,3,5,6},{0,1,2,4,5,6},{0,1,3,4,5,6},{0,2,3,4,5,6},{1,2,3,4,5,6}}:Finset (Finset (Fin 7))) := by decide
  have h1 : ({0,1,2,3,4,6}:Finset (Fin 7)) ∉ ({{0,1,2,3,5,6},{0,1,2,4,5,6},{0,1,3,4,5,6},{0,2,3,4,5,6},{1,2,3,4,5,6}}:Finset (Finset (Fin 7))) := by decide
  have h2 : ({0,1,2,3,5,6}:Finset (Fin 7)) ∉ ({{0,1,2,4,5,6},{0,1,3,4,5,6},{0,2,3,4,5,6},{1,2,3,4,5,6}}:Finset (Finset (Fin 7))) := by decide
  have h3 : ({0,1,2,4,5,6}:Finset (Fin 7)) ∉ ({{0,1,3,4,5,6},{0,2,3,4,5,6},{1,2,3,4,5,6}}:Finset (Finset (Fin 7))) := by decide
  have h4 : ({0,1,3,4,5,6}:Finset (Fin 7)) ∉ ({{0,2,3,4,5,6},{1,2,3,4,5,6}}:Finset (Finset (Fin 7))) := by decide
  have h5 : ({0,2,3,4,5,6}:Finset (Fin 7)) ∉ ({{1,2,3,4,5,6}}:Finset (Finset (Fin 7))) := by decide
  simp only [Finset.sum_insert h0,Finset.sum_insert h1,Finset.sum_insert h2,Finset.sum_insert h3,Finset.sum_insert h4,Finset.sum_insert h5,Finset.sum_singleton,starWheelHighPrincipal012345,starWheelHighPrincipal012346,starWheelHighPrincipal012356,starWheelHighPrincipal012456,starWheelHighPrincipal013456,starWheelHighPrincipal023456,starWheelHighPrincipal123456]
  ring
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent
def starWheelHighRows012345Slice00Deep0 : List StarRawTerm := [⟨1,⟨[0,0,0,0,0,0,9],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,9],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,9,14],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,9,14],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,9,13],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,9,13],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,9,13,14],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,9,13,14],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,9,12],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,9,12],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,9,12,14],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,9,12,14],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,9,11],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,9,11],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,9,11,13],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,9,11,13],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,9,11,12],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,9,11,12],[(4,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,10],[(4,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,10],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,9,10,14],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,9,10,14],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,9,10,13],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,9,10,13],[(4,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,10,12],[(4,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,10,12],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,9,10,12,14],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,9,10,12,14],[(4,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,10,11],[(4,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,10,11],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,9,10,11,13],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,9,10,11,13],[(4,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,10,11,12],[(4,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,10,11,12],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,9,10,10],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,9,10,10],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,9,10,10,12],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,9,10,10,12],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,9,10,10,11],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,9,10,10,11],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,9,10,10,11,12],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,9,10,10,11,12],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,8,9],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,8,9],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,8,9,13],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,8,9,13],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,8,9,12],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,8,9,12],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,8,9,10],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,8,9,10],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,8,9,10,12],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,8,9,10,12],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,7,9],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,7,9],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,7,9,14],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,7,9,14],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,7,9,11],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,7,9,11],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,7,9,10],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,7,9,10],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,7,9,10,11],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,7,9,10,11],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,7,8,8,9],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,7,8,8,9],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,9],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,9],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,9,13],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,9,13],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,9,12],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,9,12],[(4,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,9,10],[(4,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,9,10],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,9,10,13],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,9,10,13],[(4,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,9,10,12],[(4,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,9,10,12],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,9,10,10],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,9,10,10],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,9,10,10,12],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,9,10,10,12],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,7,7,9],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,7,7,9],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,7,7,9,10],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,7,7,9,10],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,9],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,9],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,9,13],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,9,13],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,9,12],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,9,12],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,9,11],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,9,11],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,9,11,13],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,9,11,13],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,9,11,12],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,9,11,12],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,9,10],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,9,10],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,9,10,12],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,9,10,12],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,9,10,11],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,9,10,11],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,9,10,11,12],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,9,10,11,12],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,7,7,9],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,7,7,9],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,7,7,9,11],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,7,7,9,11],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,9],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,9],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,9,14],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,9,14],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,9,12],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,9,12],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,9,12,14],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,9,12,14],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,9,11],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,9,11],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,9,11,12],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,9,11,12],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,9,10],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,9,10],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,9,10,12],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,9,10,12],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,9,10,11],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,9,10,11],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,9,10,11,12],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,9,10,11,12],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,8,8,9],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,8,8,9],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,8,8,9,12],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,8,8,9,12],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,4,9],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,4,9],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,4,9,12],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,4,9,12],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,4,9,10],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,4,9,10],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,4,9,10,12],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,4,9,10,12],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,3,9],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,3,9],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,3,9,12],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,3,9,12],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,3,9,11],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,3,9,11],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,3,9,11,12],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,3,9,11,12],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,9],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,9],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,9,14],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,9,14],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,9,11],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,9,11],[(4,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,9,10],[(4,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,9,10],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,9,10,14],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,9,10,14],[(4,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,9,10,11],[(4,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,9,10,11],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,9,10,10],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,9,10,10],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,9,10,10,11],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,9,10,10,11],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,8,8,9],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,8,8,9],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,8,8,9,10],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,8,8,9,10],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,4,9],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,4,9],[(4,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,4,9,10],[(4,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,4,9,10],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,4,9,10,10],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,4,9,10,10],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,3,9],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,3,9],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,3,9,11],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,3,9,11],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,3,9,10],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,3,9,10],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,3,9,10,11],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,3,9,10,11],[(4,1) ]⟩⟩]
def starWheelHighRows012345Slice00Deep0Group0 : StarPhaseGroup := ⟨[(4,-1)],[(1,[0,0,0,0,0,0,9]),(1,[0,0,0,0,0,0,9,14]),(1,[0,0,0,0,0,0,9,13]),(1,[0,0,0,0,0,0,9,13,14]),(1,[0,0,0,0,0,0,9,12]),(1,[0,0,0,0,0,0,9,12,14]),(1,[0,0,0,0,0,0,9,11]),(1,[0,0,0,0,0,0,9,11,13]),(1,[0,0,0,0,0,0,9,11,12]),(2,[0,0,0,0,0,0,9,10]),(1,[0,0,0,0,0,0,9,10,14]),(1,[0,0,0,0,0,0,9,10,13]),(2,[0,0,0,0,0,0,9,10,12]),(1,[0,0,0,0,0,0,9,10,12,14]),(2,[0,0,0,0,0,0,9,10,11]),(1,[0,0,0,0,0,0,9,10,11,13]),(2,[0,0,0,0,0,0,9,10,11,12]),(1,[0,0,0,0,0,0,9,10,10]),(1,[0,0,0,0,0,0,9,10,10,12]),(1,[0,0,0,0,0,0,9,10,10,11]),(1,[0,0,0,0,0,0,9,10,10,11,12]),(1,[0,0,0,0,0,0,8,8,9]),(1,[0,0,0,0,0,0,8,8,9,13]),(1,[0,0,0,0,0,0,8,8,9,12]),(1,[0,0,0,0,0,0,8,8,9,10]),(1,[0,0,0,0,0,0,8,8,9,10,12]),(1,[0,0,0,0,0,0,7,7,9]),(1,[0,0,0,0,0,0,7,7,9,14]),(1,[0,0,0,0,0,0,7,7,9,11]),(1,[0,0,0,0,0,0,7,7,9,10]),(1,[0,0,0,0,0,0,7,7,9,10,11]),(1,[0,0,0,0,0,0,7,7,8,8,9]),(1,[0,0,0,0,0,0,4,9]),(1,[0,0,0,0,0,0,4,9,13]),(1,[0,0,0,0,0,0,4,9,12]),(2,[0,0,0,0,0,0,4,9,10]),(1,[0,0,0,0,0,0,4,9,10,13]),(2,[0,0,0,0,0,0,4,9,10,12]),(1,[0,0,0,0,0,0,4,9,10,10]),(1,[0,0,0,0,0,0,4,9,10,10,12]),(1,[0,0,0,0,0,0,4,7,7,9]),(1,[0,0,0,0,0,0,4,7,7,9,10]),(1,[0,0,0,0,0,0,3,9]),(1,[0,0,0,0,0,0,3,9,13]),(1,[0,0,0,0,0,0,3,9,12]),(1,[0,0,0,0,0,0,3,9,11]),(1,[0,0,0,0,0,0,3,9,11,13]),(1,[0,0,0,0,0,0,3,9,11,12]),(1,[0,0,0,0,0,0,3,9,10]),(1,[0,0,0,0,0,0,3,9,10,12]),(1,[0,0,0,0,0,0,3,9,10,11]),(1,[0,0,0,0,0,0,3,9,10,11,12]),(1,[0,0,0,0,0,0,3,7,7,9]),(1,[0,0,0,0,0,0,3,7,7,9,11]),(1,[0,0,0,0,0,0,2,9]),(1,[0,0,0,0,0,0,2,9,14]),(1,[0,0,0,0,0,0,2,9,12]),(1,[0,0,0,0,0,0,2,9,12,14]),(1,[0,0,0,0,0,0,2,9,11]),(1,[0,0,0,0,0,0,2,9,11,12]),(1,[0,0,0,0,0,0,2,9,10]),(1,[0,0,0,0,0,0,2,9,10,12]),(1,[0,0,0,0,0,0,2,9,10,11]),(1,[0,0,0,0,0,0,2,9,10,11,12]),(1,[0,0,0,0,0,0,2,8,8,9]),(1,[0,0,0,0,0,0,2,8,8,9,12]),(1,[0,0,0,0,0,0,2,4,9]),(1,[0,0,0,0,0,0,2,4,9,12]),(1,[0,0,0,0,0,0,2,4,9,10]),(1,[0,0,0,0,0,0,2,4,9,10,12]),(1,[0,0,0,0,0,0,2,3,9]),(1,[0,0,0,0,0,0,2,3,9,12]),(1,[0,0,0,0,0,0,2,3,9,11]),(1,[0,0,0,0,0,0,2,3,9,11,12]),(1,[0,0,0,0,0,0,1,9]),(1,[0,0,0,0,0,0,1,9,14]),(1,[0,0,0,0,0,0,1,9,11]),(2,[0,0,0,0,0,0,1,9,10]),(1,[0,0,0,0,0,0,1,9,10,14]),(2,[0,0,0,0,0,0,1,9,10,11]),(1,[0,0,0,0,0,0,1,9,10,10]),(1,[0,0,0,0,0,0,1,9,10,10,11]),(1,[0,0,0,0,0,0,1,8,8,9]),(1,[0,0,0,0,0,0,1,8,8,9,10]),(1,[0,0,0,0,0,0,1,4,9]),(2,[0,0,0,0,0,0,1,4,9,10]),(1,[0,0,0,0,0,0,1,4,9,10,10]),(1,[0,0,0,0,0,0,1,3,9]),(1,[0,0,0,0,0,0,1,3,9,11]),(1,[0,0,0,0,0,0,1,3,9,10]),(1,[0,0,0,0,0,0,1,3,9,10,11])]⟩
lemma starWheelHighRows012345Slice00Deep0Group0_coeff (v : Fin 16→ℝ) : starGroupRealCoeff (Function.update v 0 1) starWheelHighRows012345Slice00Deep0Group0=((v 9)*(1+(v 1)+(v 10)+(v 12)+(v 13)+(v 2)+((v 7))^2+((v 1)*(v 10))+((v 10)*(v 12))+((v 12)*(v 2)))*(1+(v 10)+(v 11)+(v 14)+(v 3)+(v 4)+((v 8))^2+((v 10)*(v 11))+((v 10)*(v 4))+((v 11)*(v 3)))) := by
  simp [starWheelHighRows012345Slice00Deep0Group0,starGroupRealCoeff,starProd,Function.update] <;> ring
lemma starWheelHighRows012345Slice00Deep0Group0_angle (θ : Fin 6→ℝ) : starAngle θ starWheelHighRows012345Slice00Deep0Group0.angle=(-(θ 4)) := by
  simp [starWheelHighRows012345Slice00Deep0Group0,starAngle] <;> ring
def starWheelHighRows012345Slice00Deep0Group1 : StarPhaseGroup := ⟨[(4,1)],[(1,[0,0,0,0,0,0,9]),(1,[0,0,0,0,0,0,9,14]),(1,[0,0,0,0,0,0,9,13]),(1,[0,0,0,0,0,0,9,13,14]),(1,[0,0,0,0,0,0,9,12]),(1,[0,0,0,0,0,0,9,12,14]),(1,[0,0,0,0,0,0,9,11]),(1,[0,0,0,0,0,0,9,11,13]),(1,[0,0,0,0,0,0,9,11,12]),(2,[0,0,0,0,0,0,9,10]),(1,[0,0,0,0,0,0,9,10,14]),(1,[0,0,0,0,0,0,9,10,13]),(2,[0,0,0,0,0,0,9,10,12]),(1,[0,0,0,0,0,0,9,10,12,14]),(2,[0,0,0,0,0,0,9,10,11]),(1,[0,0,0,0,0,0,9,10,11,13]),(2,[0,0,0,0,0,0,9,10,11,12]),(1,[0,0,0,0,0,0,9,10,10]),(1,[0,0,0,0,0,0,9,10,10,12]),(1,[0,0,0,0,0,0,9,10,10,11]),(1,[0,0,0,0,0,0,9,10,10,11,12]),(1,[0,0,0,0,0,0,8,8,9]),(1,[0,0,0,0,0,0,8,8,9,13]),(1,[0,0,0,0,0,0,8,8,9,12]),(1,[0,0,0,0,0,0,8,8,9,10]),(1,[0,0,0,0,0,0,8,8,9,10,12]),(1,[0,0,0,0,0,0,7,7,9]),(1,[0,0,0,0,0,0,7,7,9,14]),(1,[0,0,0,0,0,0,7,7,9,11]),(1,[0,0,0,0,0,0,7,7,9,10]),(1,[0,0,0,0,0,0,7,7,9,10,11]),(1,[0,0,0,0,0,0,7,7,8,8,9]),(1,[0,0,0,0,0,0,4,9]),(1,[0,0,0,0,0,0,4,9,13]),(1,[0,0,0,0,0,0,4,9,12]),(2,[0,0,0,0,0,0,4,9,10]),(1,[0,0,0,0,0,0,4,9,10,13]),(2,[0,0,0,0,0,0,4,9,10,12]),(1,[0,0,0,0,0,0,4,9,10,10]),(1,[0,0,0,0,0,0,4,9,10,10,12]),(1,[0,0,0,0,0,0,4,7,7,9]),(1,[0,0,0,0,0,0,4,7,7,9,10]),(1,[0,0,0,0,0,0,3,9]),(1,[0,0,0,0,0,0,3,9,13]),(1,[0,0,0,0,0,0,3,9,12]),(1,[0,0,0,0,0,0,3,9,11]),(1,[0,0,0,0,0,0,3,9,11,13]),(1,[0,0,0,0,0,0,3,9,11,12]),(1,[0,0,0,0,0,0,3,9,10]),(1,[0,0,0,0,0,0,3,9,10,12]),(1,[0,0,0,0,0,0,3,9,10,11]),(1,[0,0,0,0,0,0,3,9,10,11,12]),(1,[0,0,0,0,0,0,3,7,7,9]),(1,[0,0,0,0,0,0,3,7,7,9,11]),(1,[0,0,0,0,0,0,2,9]),(1,[0,0,0,0,0,0,2,9,14]),(1,[0,0,0,0,0,0,2,9,12]),(1,[0,0,0,0,0,0,2,9,12,14]),(1,[0,0,0,0,0,0,2,9,11]),(1,[0,0,0,0,0,0,2,9,11,12]),(1,[0,0,0,0,0,0,2,9,10]),(1,[0,0,0,0,0,0,2,9,10,12]),(1,[0,0,0,0,0,0,2,9,10,11]),(1,[0,0,0,0,0,0,2,9,10,11,12]),(1,[0,0,0,0,0,0,2,8,8,9]),(1,[0,0,0,0,0,0,2,8,8,9,12]),(1,[0,0,0,0,0,0,2,4,9]),(1,[0,0,0,0,0,0,2,4,9,12]),(1,[0,0,0,0,0,0,2,4,9,10]),(1,[0,0,0,0,0,0,2,4,9,10,12]),(1,[0,0,0,0,0,0,2,3,9]),(1,[0,0,0,0,0,0,2,3,9,12]),(1,[0,0,0,0,0,0,2,3,9,11]),(1,[0,0,0,0,0,0,2,3,9,11,12]),(1,[0,0,0,0,0,0,1,9]),(1,[0,0,0,0,0,0,1,9,14]),(1,[0,0,0,0,0,0,1,9,11]),(2,[0,0,0,0,0,0,1,9,10]),(1,[0,0,0,0,0,0,1,9,10,14]),(2,[0,0,0,0,0,0,1,9,10,11]),(1,[0,0,0,0,0,0,1,9,10,10]),(1,[0,0,0,0,0,0,1,9,10,10,11]),(1,[0,0,0,0,0,0,1,8,8,9]),(1,[0,0,0,0,0,0,1,8,8,9,10]),(1,[0,0,0,0,0,0,1,4,9]),(2,[0,0,0,0,0,0,1,4,9,10]),(1,[0,0,0,0,0,0,1,4,9,10,10]),(1,[0,0,0,0,0,0,1,3,9]),(1,[0,0,0,0,0,0,1,3,9,11]),(1,[0,0,0,0,0,0,1,3,9,10]),(1,[0,0,0,0,0,0,1,3,9,10,11])]⟩
lemma starWheelHighRows012345Slice00Deep0Group1_coeff (v : Fin 16→ℝ) : starGroupRealCoeff (Function.update v 0 1) starWheelHighRows012345Slice00Deep0Group1=((v 9)*(1+(v 1)+(v 10)+(v 12)+(v 13)+(v 2)+((v 7))^2+((v 1)*(v 10))+((v 10)*(v 12))+((v 12)*(v 2)))*(1+(v 10)+(v 11)+(v 14)+(v 3)+(v 4)+((v 8))^2+((v 10)*(v 11))+((v 10)*(v 4))+((v 11)*(v 3)))) := by
  simp [starWheelHighRows012345Slice00Deep0Group1,starGroupRealCoeff,starProd,Function.update] <;> ring
lemma starWheelHighRows012345Slice00Deep0Group1_angle (θ : Fin 6→ℝ) : starAngle θ starWheelHighRows012345Slice00Deep0Group1.angle=(θ 4) := by
  simp [starWheelHighRows012345Slice00Deep0Group1,starAngle] <;> ring
def starWheelHighRows012345Slice00Deep0GroupList : List StarPhaseGroup := [starWheelHighRows012345Slice00Deep0Group0,starWheelHighRows012345Slice00Deep0Group1]
theorem starWheelHighRows012345Slice00Deep0GroupList_exact : starRawTransparentNormalize (starPhaseGroupsExpand starWheelHighRows012345Slice00Deep0GroupList) = starRawTransparentNormalize starWheelHighRows012345Slice00Deep0 := by decide +kernel
lemma starWheelHighRows012345Slice00Deep0_factored_gap (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starRawGap (Function.update v 0 1) θ starWheelHighRows012345Slice00Deep0 = (starWheelSignedPhaseTerm (((v 9)*(1+(v 1)+(v 10)+(v 12)+(v 13)+(v 2)+((v 7))^2+((v 1)*(v 10))+((v 10)*(v 12))+((v 12)*(v 2)))*(1+(v 10)+(v 11)+(v 14)+(v 3)+(v 4)+((v 8))^2+((v 10)*(v 11))+((v 10)*(v 4))+((v 11)*(v 3))))) ((-(θ 4)))+starWheelSignedPhaseTerm (((v 9)*(1+(v 1)+(v 10)+(v 12)+(v 13)+(v 2)+((v 7))^2+((v 1)*(v 10))+((v 10)*(v 12))+((v 12)*(v 2)))*(1+(v 10)+(v 11)+(v 14)+(v 3)+(v 4)+((v 8))^2+((v 10)*(v 11))+((v 10)*(v 4))+((v 11)*(v 3))))) ((θ 4))) := by
  rw [←starWheelTransparentNormalize_gap (Function.update v 0 1) θ starWheelHighRows012345Slice00Deep0,←starWheelHighRows012345Slice00Deep0GroupList_exact,starWheelTransparentNormalize_gap]
  simp only [starWheelHighRows012345Slice00Deep0GroupList,starPhaseGroupsExpand_cons,starRawGap_append,starWheelSignedGroup_gap,starWheelHighRows012345Slice00Deep0Group0_coeff,starWheelHighRows012345Slice00Deep0Group1_coeff,starWheelHighRows012345Slice00Deep0Group0_angle,starWheelHighRows012345Slice00Deep0Group1_angle]
  simp [starPhaseGroupsExpand,starRawGap,starRawSum] <;> ring
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators

theorem starWheelHighGap012345Slice00Deep0 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2) (h2 : v 5*v 6=v 15+(v 9)^2) :
  starWheelSlice6Deep (starWheelHighLocal012345Matrix v 0) 0 0 0-starWheelSlice6Deep (starWheelHighLocal012345Matrix v θ) 0 0 0=starRawGap (Function.update v 0 1) θ starWheelHighRows012345Slice00Deep0 := by
  let Q3 : ℂ := (((v 11:ℂ))^2*(1+(v 1:ℂ)+(v 12:ℂ))*(1+(v 10:ℂ)+(v 2:ℂ))*(1+(v 10:ℂ)+(v 3:ℂ))*(1+(v 12:ℂ)+(v 6:ℂ)))
  let Q4 : ℂ := (((v 9:ℂ))^2*(1+(v 1:ℂ)+(v 12:ℂ))*(1+(v 10:ℂ)+(v 2:ℂ))*(1+(v 10:ℂ)+(v 3:ℂ))*(1+(v 11:ℂ)+(v 4:ℂ)))
  let Q6 : ℂ := ((-1)*(v 9:ℂ)*(1+(v 10:ℂ)+(v 3:ℂ))*(1+(v 11:ℂ)+(v 4:ℂ))*((-2)+phase (-(θ 4))+phase (θ 4)))
  let Q7 : ℂ := ((-1)*(v 9:ℂ)*((-2)+phase (-(θ 4))+phase (θ 4))*(1+(v 1:ℂ)+(v 10:ℂ)+(v 12:ℂ)+(v 13:ℂ)+(v 2:ℂ)+((v 7:ℂ))^2+((v 1:ℂ)*(v 10:ℂ))+((v 10:ℂ)*(v 12:ℂ))+((v 12:ℂ)*(v 2:ℂ))))
  have G : starWheelSlice6Deep (starWheelHighLocal012345Matrix v 0) 0 0 0-starWheelSlice6Deep (starWheelHighLocal012345Matrix v θ) 0 0 0 = starRawGap (Function.update v 0 1) θ starWheelHighRows012345Slice00Deep0+Q3*(phase (θ 3)*phase (-(θ 3))-1)+Q4*(phase (θ 4)*phase (-(θ 4))-1)+Q6*((v 1:ℂ)*(v 2:ℂ)-(v 13:ℂ)-(v 7:ℂ)^2)+Q7*((v 3:ℂ)*(v 4:ℂ)-(v 14:ℂ)-(v 8:ℂ)^2) := by
    rw [starWheelHighRows012345Slice00Deep0_factored_gap]
    change ((-1:ℂ)^0)*(1+(v 1:ℂ)+(v 12:ℂ))*(((-1:ℂ)^0)*(1+(v 2:ℂ)+(v 10:ℂ))*(((-1:ℂ)^0)*(1+(v 3:ℂ)+(v 10:ℂ))*(((1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(1+(v 6:ℂ)+(v 12:ℂ))-(1+(v 4:ℂ)+(v 11:ℂ))*(1-(v 9:ℂ)*phase ((0 : Fin 6→ℝ) 4))*(1-(v 9:ℂ)*phase (-((0 : Fin 6→ℝ) 4)))-((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1+(v 6:ℂ)+(v 12:ℂ))+((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(1-(v 9:ℂ)*phase ((0 : Fin 6→ℝ) 4))*(0)+(0)*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1-(v 9:ℂ)*phase (-((0 : Fin 6→ℝ) 4)))-(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(0)))))-(((-1:ℂ)^0)*(1+(v 1:ℂ)+(v 12:ℂ))*(((-1:ℂ)^0)*(1+(v 2:ℂ)+(v 10:ℂ))*(((-1:ℂ)^0)*(1+(v 3:ℂ)+(v 10:ℂ))*(((1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(1+(v 6:ℂ)+(v 12:ℂ))-(1+(v 4:ℂ)+(v 11:ℂ))*(1-(v 9:ℂ)*phase (θ 4))*(1-(v 9:ℂ)*phase (-(θ 4)))-((v 11:ℂ)*phase (θ 3))*((v 11:ℂ)*phase (-(θ 3)))*(1+(v 6:ℂ)+(v 12:ℂ))+((v 11:ℂ)*phase (θ 3))*(1-(v 9:ℂ)*phase (θ 4))*(0)+(0)*((v 11:ℂ)*phase (-(θ 3)))*(1-(v 9:ℂ)*phase (-(θ 4)))-(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(0))))))=_
    simp [starWheelSignedPhaseTerm,Q3,Q4,Q6,Q7,phase_add,phase_zero,neg_add,neg_neg,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow] <;> push_cast <;> ring
  have R3 : phase (θ 3)*phase (-(θ 3))-1=0 := by rw [phase_unit,sub_self]
  have R4 : phase (θ 4)*phase (-(θ 4))-1=0 := by rw [phase_unit,sub_self]
  have Hc6 : (v 1:ℂ)*(v 2:ℂ)=(v 13:ℂ)+(v 7:ℂ)^2 := by exact_mod_cast h0
  have R6 : (v 1:ℂ)*(v 2:ℂ)-(v 13:ℂ)-(v 7:ℂ)^2=0 := by linear_combination Hc6
  have Hc7 : (v 3:ℂ)*(v 4:ℂ)=(v 14:ℂ)+(v 8:ℂ)^2 := by exact_mod_cast h1
  have R7 : (v 3:ℂ)*(v 4:ℂ)-(v 14:ℂ)-(v 8:ℂ)^2=0 := by linear_combination Hc7
  simpa only [R3,R4,R6,R7,mul_zero,add_zero,zero_add] using G
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent
def starWheelHighRows012345Slice00Deep1 : List StarRawTerm := [⟨-1,⟨[0,0,0,0,0,0,9],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,9],[(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,9,13],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,9,13],[(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,9,12],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,9,12],[(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,9,10],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,9,10],[(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,9,10,12],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,9,10,12],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,15],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,15],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,13,15],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,13,15],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,12],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,12],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,12,15],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,12,15],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,12,13],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,12,13],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,12,12],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,12,12],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,11],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,11],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,11,13],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,11,13],[(2,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,11,12],[(2,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,11,12],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,11,12,13],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,11,12,13],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,11,12,12],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,11,12,12],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,10,15],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,10,15],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,10,12],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,10,12],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,10,12,15],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,10,12,15],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,10,12,12],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,10,12,12],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,10,11],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,10,11],[(2,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,10,11,12],[(2,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,10,11,12],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,10,11,12,12],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,10,11,12,12],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,9],[(2,-1),(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,9],[(2,-1),(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,9],[(2,1),(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,9],[(2,1),(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,9,13],[(2,-1),(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,9,13],[(2,-1),(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,9,13],[(2,1),(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,9,13],[(2,1),(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,9,12],[(2,-1),(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,9,12],[(2,-1),(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,9,12],[(2,1),(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,9,12],[(2,1),(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,9,10],[(2,-1),(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,9,10],[(2,-1),(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,9,10],[(2,1),(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,9,10],[(2,1),(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,9,10,12],[(2,-1),(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,9,10,12],[(2,-1),(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,9,10,12],[(2,1),(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,9,10,12],[(2,1),(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,8,9],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,8,9],[(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,8,9,13],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,8,9,13],[(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,8,9,12],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,8,9,12],[(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,8,9,10],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,8,9,10],[(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,8,9,10,12],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,8,9,10,12],[(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,7,9],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,7,9],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,7,8,15],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,7,8,15],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,7,8,12],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,7,8,12],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,7,8,11],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,7,8,11],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,7,8,11,12],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,7,8,11,12],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,7,8,9],[(2,-1),(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,7,8,9],[(2,-1),(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,7,8,9],[(2,1),(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,7,8,9],[(2,1),(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,7,8,8,9],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,7,8,8,9],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,6,8],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,6,8],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,6,8,13],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,6,8,13],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,6,8,12],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,6,8,12],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,6,8,11],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,6,8,11],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,6,8,11,13],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,6,8,11,13],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,6,8,11,12],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,6,8,11,12],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,6,8,10],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,6,8,10],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,6,8,10,12],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,6,8,10,12],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,6,8,10,11],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,6,8,10,11],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,6,8,10,11,12],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,6,8,10,11,12],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,6,7,7,8],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,6,7,7,8],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,6,7,7,8,11],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,6,7,7,8,11],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,8],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,8],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,8,13],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,8,13],[(2,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,8,12],[(2,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,8,12],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,8,12,13],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,8,12,13],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,8,12,12],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,8,12,12],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,8,10],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,8,10],[(2,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,8,10,12],[(2,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,8,10,12],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,8,10,12,12],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,8,10,12,12],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,7,7,8],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,7,7,8],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,7,7,8,12],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,7,7,8,12],[(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,2,9],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,2,9],[(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,2,9,12],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,2,9,12],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,8,15],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,8,15],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,8,12],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,8,12],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,8,12,15],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,8,12,15],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,8,12,12],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,8,12,12],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,8,11],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,8,11],[(2,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,8,11,12],[(2,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,8,11,12],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,8,11,12,12],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,8,11,12,12],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,8,9],[(2,-1),(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,8,9],[(2,-1),(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,8,9],[(2,1),(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,8,9],[(2,1),(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,8,9,12],[(2,-1),(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,8,9,12],[(2,-1),(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,8,9,12],[(2,1),(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,8,9,12],[(2,1),(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,2,8,8,9],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,2,8,8,9],[(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,2,8,8,9,12],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,2,8,8,9,12],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,6,8],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,6,8],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,6,8,12],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,6,8,12],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,6,8,11],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,6,8,11],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,6,8,11,12],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,6,8,11,12],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,5,8],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,5,8],[(2,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,5,8,12],[(2,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,5,8,12],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,5,8,12,12],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,5,8,12,12],[(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,1,9],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,1,9],[(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,1,9,10],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,1,9,10],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,8,15],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,8,15],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,8,12],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,8,12],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,8,11],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,8,11],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,8,11,12],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,8,11,12],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,8,10,15],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,8,10,15],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,8,10,12],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,8,10,12],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,8,10,11],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,8,10,11],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,8,10,11,12],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,8,10,11,12],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,8,9],[(2,-1),(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,8,9],[(2,-1),(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,8,9],[(2,1),(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,8,9],[(2,1),(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,8,9,10],[(2,-1),(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,8,9,10],[(2,-1),(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,8,9,10],[(2,1),(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,8,9,10],[(2,1),(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,1,8,8,9],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,1,8,8,9],[(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,1,8,8,9,10],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,1,8,8,9,10],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,6,8],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,6,8],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,6,8,11],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,6,8,11],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,6,8,10],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,6,8,10],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,6,8,10,11],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,6,8,10,11],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,5,8],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,5,8],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,5,8,12],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,5,8,12],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,5,8,10],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,5,8,10],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,5,8,10,12],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,5,8,10,12],[(2,1) ]⟩⟩]
def starWheelHighRows012345Slice00Deep1Group0 : StarPhaseGroup := ⟨[(2,-1),(4,-1)],[(1,[0,0,0,0,0,0,8,9]),(1,[0,0,0,0,0,0,8,9,13]),(1,[0,0,0,0,0,0,8,9,12]),(1,[0,0,0,0,0,0,8,9,10]),(1,[0,0,0,0,0,0,8,9,10,12]),(1,[0,0,0,0,0,0,7,7,8,9]),(1,[0,0,0,0,0,0,2,8,9]),(1,[0,0,0,0,0,0,2,8,9,12]),(1,[0,0,0,0,0,0,1,8,9]),(1,[0,0,0,0,0,0,1,8,9,10])]⟩
lemma starWheelHighRows012345Slice00Deep1Group0_coeff (v : Fin 16→ℝ) : starGroupRealCoeff (Function.update v 0 1) starWheelHighRows012345Slice00Deep1Group0=((v 8)*(v 9)*(1+(v 1)+(v 10)+(v 12)+(v 13)+(v 2)+((v 7))^2+((v 1)*(v 10))+((v 10)*(v 12))+((v 12)*(v 2)))) := by
  simp [starWheelHighRows012345Slice00Deep1Group0,starGroupRealCoeff,starProd,Function.update] <;> ring
lemma starWheelHighRows012345Slice00Deep1Group0_angle (θ : Fin 6→ℝ) : starAngle θ starWheelHighRows012345Slice00Deep1Group0.angle=(-(θ 2))+(-(θ 4)) := by
  simp [starWheelHighRows012345Slice00Deep1Group0,starAngle] <;> ring
def starWheelHighRows012345Slice00Deep1Group1 : StarPhaseGroup := ⟨[(2,-1)],[(1,[0,0,0,0,0,0,8,15]),(1,[0,0,0,0,0,0,8,13,15]),(1,[0,0,0,0,0,0,8,12]),(1,[0,0,0,0,0,0,8,12,15]),(1,[0,0,0,0,0,0,8,12,13]),(1,[0,0,0,0,0,0,8,12,12]),(1,[0,0,0,0,0,0,8,11]),(1,[0,0,0,0,0,0,8,11,13]),(2,[0,0,0,0,0,0,8,11,12]),(1,[0,0,0,0,0,0,8,11,12,13]),(1,[0,0,0,0,0,0,8,11,12,12]),(1,[0,0,0,0,0,0,8,10,15]),(1,[0,0,0,0,0,0,8,10,12]),(1,[0,0,0,0,0,0,8,10,12,15]),(1,[0,0,0,0,0,0,8,10,12,12]),(1,[0,0,0,0,0,0,8,10,11]),(2,[0,0,0,0,0,0,8,10,11,12]),(1,[0,0,0,0,0,0,8,10,11,12,12]),(1,[0,0,0,0,0,0,7,7,8,15]),(1,[0,0,0,0,0,0,7,7,8,12]),(1,[0,0,0,0,0,0,7,7,8,11]),(1,[0,0,0,0,0,0,7,7,8,11,12]),(1,[0,0,0,0,0,0,6,8]),(1,[0,0,0,0,0,0,6,8,13]),(1,[0,0,0,0,0,0,6,8,12]),(1,[0,0,0,0,0,0,6,8,11]),(1,[0,0,0,0,0,0,6,8,11,13]),(1,[0,0,0,0,0,0,6,8,11,12]),(1,[0,0,0,0,0,0,6,8,10]),(1,[0,0,0,0,0,0,6,8,10,12]),(1,[0,0,0,0,0,0,6,8,10,11]),(1,[0,0,0,0,0,0,6,8,10,11,12]),(1,[0,0,0,0,0,0,6,7,7,8]),(1,[0,0,0,0,0,0,6,7,7,8,11]),(1,[0,0,0,0,0,0,5,8]),(1,[0,0,0,0,0,0,5,8,13]),(2,[0,0,0,0,0,0,5,8,12]),(1,[0,0,0,0,0,0,5,8,12,13]),(1,[0,0,0,0,0,0,5,8,12,12]),(1,[0,0,0,0,0,0,5,8,10]),(2,[0,0,0,0,0,0,5,8,10,12]),(1,[0,0,0,0,0,0,5,8,10,12,12]),(1,[0,0,0,0,0,0,5,7,7,8]),(1,[0,0,0,0,0,0,5,7,7,8,12]),(1,[0,0,0,0,0,0,2,8,15]),(1,[0,0,0,0,0,0,2,8,12]),(1,[0,0,0,0,0,0,2,8,12,15]),(1,[0,0,0,0,0,0,2,8,12,12]),(1,[0,0,0,0,0,0,2,8,11]),(2,[0,0,0,0,0,0,2,8,11,12]),(1,[0,0,0,0,0,0,2,8,11,12,12]),(1,[0,0,0,0,0,0,2,6,8]),(1,[0,0,0,0,0,0,2,6,8,12]),(1,[0,0,0,0,0,0,2,6,8,11]),(1,[0,0,0,0,0,0,2,6,8,11,12]),(1,[0,0,0,0,0,0,2,5,8]),(2,[0,0,0,0,0,0,2,5,8,12]),(1,[0,0,0,0,0,0,2,5,8,12,12]),(1,[0,0,0,0,0,0,1,8,15]),(1,[0,0,0,0,0,0,1,8,12]),(1,[0,0,0,0,0,0,1,8,11]),(1,[0,0,0,0,0,0,1,8,11,12]),(1,[0,0,0,0,0,0,1,8,10,15]),(1,[0,0,0,0,0,0,1,8,10,12]),(1,[0,0,0,0,0,0,1,8,10,11]),(1,[0,0,0,0,0,0,1,8,10,11,12]),(1,[0,0,0,0,0,0,1,6,8]),(1,[0,0,0,0,0,0,1,6,8,11]),(1,[0,0,0,0,0,0,1,6,8,10]),(1,[0,0,0,0,0,0,1,6,8,10,11]),(1,[0,0,0,0,0,0,1,5,8]),(1,[0,0,0,0,0,0,1,5,8,12]),(1,[0,0,0,0,0,0,1,5,8,10]),(1,[0,0,0,0,0,0,1,5,8,10,12])]⟩
lemma starWheelHighRows012345Slice00Deep1Group1_coeff (v : Fin 16→ℝ) : starGroupRealCoeff (Function.update v 0 1) starWheelHighRows012345Slice00Deep1Group1=((v 8)*((v 11)+(v 12)+(v 15)+(v 5)+(v 6)+((v 11)*(v 12))+((v 11)*(v 6))+((v 12)*(v 5)))*(1+(v 1)+(v 10)+(v 12)+(v 13)+(v 2)+((v 7))^2+((v 1)*(v 10))+((v 10)*(v 12))+((v 12)*(v 2)))) := by
  simp [starWheelHighRows012345Slice00Deep1Group1,starGroupRealCoeff,starProd,Function.update] <;> ring
lemma starWheelHighRows012345Slice00Deep1Group1_angle (θ : Fin 6→ℝ) : starAngle θ starWheelHighRows012345Slice00Deep1Group1.angle=(-(θ 2)) := by
  simp [starWheelHighRows012345Slice00Deep1Group1,starAngle] <;> ring
def starWheelHighRows012345Slice00Deep1Group2 : StarPhaseGroup := ⟨[(2,-1),(4,1)],[(1,[0,0,0,0,0,0,8,9]),(1,[0,0,0,0,0,0,8,9,13]),(1,[0,0,0,0,0,0,8,9,12]),(1,[0,0,0,0,0,0,8,9,10]),(1,[0,0,0,0,0,0,8,9,10,12]),(1,[0,0,0,0,0,0,7,7,8,9]),(1,[0,0,0,0,0,0,2,8,9]),(1,[0,0,0,0,0,0,2,8,9,12]),(1,[0,0,0,0,0,0,1,8,9]),(1,[0,0,0,0,0,0,1,8,9,10])]⟩
lemma starWheelHighRows012345Slice00Deep1Group2_coeff (v : Fin 16→ℝ) : starGroupRealCoeff (Function.update v 0 1) starWheelHighRows012345Slice00Deep1Group2=((v 8)*(v 9)*(1+(v 1)+(v 10)+(v 12)+(v 13)+(v 2)+((v 7))^2+((v 1)*(v 10))+((v 10)*(v 12))+((v 12)*(v 2)))) := by
  simp [starWheelHighRows012345Slice00Deep1Group2,starGroupRealCoeff,starProd,Function.update] <;> ring
lemma starWheelHighRows012345Slice00Deep1Group2_angle (θ : Fin 6→ℝ) : starAngle θ starWheelHighRows012345Slice00Deep1Group2.angle=(-(θ 2))+(θ 4) := by
  simp [starWheelHighRows012345Slice00Deep1Group2,starAngle] <;> ring
def starWheelHighRows012345Slice00Deep1Group3 : StarPhaseGroup := ⟨[(4,-1)],[(-1,[0,0,0,0,0,0,9]),(-1,[0,0,0,0,0,0,9,13]),(-1,[0,0,0,0,0,0,9,12]),(-1,[0,0,0,0,0,0,9,10]),(-1,[0,0,0,0,0,0,9,10,12]),(-1,[0,0,0,0,0,0,8,8,9]),(-1,[0,0,0,0,0,0,8,8,9,13]),(-1,[0,0,0,0,0,0,8,8,9,12]),(-1,[0,0,0,0,0,0,8,8,9,10]),(-1,[0,0,0,0,0,0,8,8,9,10,12]),(-1,[0,0,0,0,0,0,7,7,9]),(-1,[0,0,0,0,0,0,7,7,8,8,9]),(-1,[0,0,0,0,0,0,2,9]),(-1,[0,0,0,0,0,0,2,9,12]),(-1,[0,0,0,0,0,0,2,8,8,9]),(-1,[0,0,0,0,0,0,2,8,8,9,12]),(-1,[0,0,0,0,0,0,1,9]),(-1,[0,0,0,0,0,0,1,9,10]),(-1,[0,0,0,0,0,0,1,8,8,9]),(-1,[0,0,0,0,0,0,1,8,8,9,10])]⟩
lemma starWheelHighRows012345Slice00Deep1Group3_coeff (v : Fin 16→ℝ) : starGroupRealCoeff (Function.update v 0 1) starWheelHighRows012345Slice00Deep1Group3=((-1)*(v 9)*(1+((v 8))^2)*(1+(v 1)+(v 10)+(v 12)+(v 13)+(v 2)+((v 7))^2+((v 1)*(v 10))+((v 10)*(v 12))+((v 12)*(v 2)))) := by
  simp [starWheelHighRows012345Slice00Deep1Group3,starGroupRealCoeff,starProd,Function.update] <;> ring
lemma starWheelHighRows012345Slice00Deep1Group3_angle (θ : Fin 6→ℝ) : starAngle θ starWheelHighRows012345Slice00Deep1Group3.angle=(-(θ 4)) := by
  simp [starWheelHighRows012345Slice00Deep1Group3,starAngle] <;> ring
def starWheelHighRows012345Slice00Deep1Group4 : StarPhaseGroup := ⟨[(4,1)],[(-1,[0,0,0,0,0,0,9]),(-1,[0,0,0,0,0,0,9,13]),(-1,[0,0,0,0,0,0,9,12]),(-1,[0,0,0,0,0,0,9,10]),(-1,[0,0,0,0,0,0,9,10,12]),(-1,[0,0,0,0,0,0,8,8,9]),(-1,[0,0,0,0,0,0,8,8,9,13]),(-1,[0,0,0,0,0,0,8,8,9,12]),(-1,[0,0,0,0,0,0,8,8,9,10]),(-1,[0,0,0,0,0,0,8,8,9,10,12]),(-1,[0,0,0,0,0,0,7,7,9]),(-1,[0,0,0,0,0,0,7,7,8,8,9]),(-1,[0,0,0,0,0,0,2,9]),(-1,[0,0,0,0,0,0,2,9,12]),(-1,[0,0,0,0,0,0,2,8,8,9]),(-1,[0,0,0,0,0,0,2,8,8,9,12]),(-1,[0,0,0,0,0,0,1,9]),(-1,[0,0,0,0,0,0,1,9,10]),(-1,[0,0,0,0,0,0,1,8,8,9]),(-1,[0,0,0,0,0,0,1,8,8,9,10])]⟩
lemma starWheelHighRows012345Slice00Deep1Group4_coeff (v : Fin 16→ℝ) : starGroupRealCoeff (Function.update v 0 1) starWheelHighRows012345Slice00Deep1Group4=((-1)*(v 9)*(1+((v 8))^2)*(1+(v 1)+(v 10)+(v 12)+(v 13)+(v 2)+((v 7))^2+((v 1)*(v 10))+((v 10)*(v 12))+((v 12)*(v 2)))) := by
  simp [starWheelHighRows012345Slice00Deep1Group4,starGroupRealCoeff,starProd,Function.update] <;> ring
lemma starWheelHighRows012345Slice00Deep1Group4_angle (θ : Fin 6→ℝ) : starAngle θ starWheelHighRows012345Slice00Deep1Group4.angle=(θ 4) := by
  simp [starWheelHighRows012345Slice00Deep1Group4,starAngle] <;> ring
def starWheelHighRows012345Slice00Deep1Group5 : StarPhaseGroup := ⟨[(2,1),(4,-1)],[(1,[0,0,0,0,0,0,8,9]),(1,[0,0,0,0,0,0,8,9,13]),(1,[0,0,0,0,0,0,8,9,12]),(1,[0,0,0,0,0,0,8,9,10]),(1,[0,0,0,0,0,0,8,9,10,12]),(1,[0,0,0,0,0,0,7,7,8,9]),(1,[0,0,0,0,0,0,2,8,9]),(1,[0,0,0,0,0,0,2,8,9,12]),(1,[0,0,0,0,0,0,1,8,9]),(1,[0,0,0,0,0,0,1,8,9,10])]⟩
lemma starWheelHighRows012345Slice00Deep1Group5_coeff (v : Fin 16→ℝ) : starGroupRealCoeff (Function.update v 0 1) starWheelHighRows012345Slice00Deep1Group5=((v 8)*(v 9)*(1+(v 1)+(v 10)+(v 12)+(v 13)+(v 2)+((v 7))^2+((v 1)*(v 10))+((v 10)*(v 12))+((v 12)*(v 2)))) := by
  simp [starWheelHighRows012345Slice00Deep1Group5,starGroupRealCoeff,starProd,Function.update] <;> ring
lemma starWheelHighRows012345Slice00Deep1Group5_angle (θ : Fin 6→ℝ) : starAngle θ starWheelHighRows012345Slice00Deep1Group5.angle=(θ 2)+(-(θ 4)) := by
  simp [starWheelHighRows012345Slice00Deep1Group5,starAngle] <;> ring
def starWheelHighRows012345Slice00Deep1Group6 : StarPhaseGroup := ⟨[(2,1)],[(1,[0,0,0,0,0,0,8,15]),(1,[0,0,0,0,0,0,8,13,15]),(1,[0,0,0,0,0,0,8,12]),(1,[0,0,0,0,0,0,8,12,15]),(1,[0,0,0,0,0,0,8,12,13]),(1,[0,0,0,0,0,0,8,12,12]),(1,[0,0,0,0,0,0,8,11]),(1,[0,0,0,0,0,0,8,11,13]),(2,[0,0,0,0,0,0,8,11,12]),(1,[0,0,0,0,0,0,8,11,12,13]),(1,[0,0,0,0,0,0,8,11,12,12]),(1,[0,0,0,0,0,0,8,10,15]),(1,[0,0,0,0,0,0,8,10,12]),(1,[0,0,0,0,0,0,8,10,12,15]),(1,[0,0,0,0,0,0,8,10,12,12]),(1,[0,0,0,0,0,0,8,10,11]),(2,[0,0,0,0,0,0,8,10,11,12]),(1,[0,0,0,0,0,0,8,10,11,12,12]),(1,[0,0,0,0,0,0,7,7,8,15]),(1,[0,0,0,0,0,0,7,7,8,12]),(1,[0,0,0,0,0,0,7,7,8,11]),(1,[0,0,0,0,0,0,7,7,8,11,12]),(1,[0,0,0,0,0,0,6,8]),(1,[0,0,0,0,0,0,6,8,13]),(1,[0,0,0,0,0,0,6,8,12]),(1,[0,0,0,0,0,0,6,8,11]),(1,[0,0,0,0,0,0,6,8,11,13]),(1,[0,0,0,0,0,0,6,8,11,12]),(1,[0,0,0,0,0,0,6,8,10]),(1,[0,0,0,0,0,0,6,8,10,12]),(1,[0,0,0,0,0,0,6,8,10,11]),(1,[0,0,0,0,0,0,6,8,10,11,12]),(1,[0,0,0,0,0,0,6,7,7,8]),(1,[0,0,0,0,0,0,6,7,7,8,11]),(1,[0,0,0,0,0,0,5,8]),(1,[0,0,0,0,0,0,5,8,13]),(2,[0,0,0,0,0,0,5,8,12]),(1,[0,0,0,0,0,0,5,8,12,13]),(1,[0,0,0,0,0,0,5,8,12,12]),(1,[0,0,0,0,0,0,5,8,10]),(2,[0,0,0,0,0,0,5,8,10,12]),(1,[0,0,0,0,0,0,5,8,10,12,12]),(1,[0,0,0,0,0,0,5,7,7,8]),(1,[0,0,0,0,0,0,5,7,7,8,12]),(1,[0,0,0,0,0,0,2,8,15]),(1,[0,0,0,0,0,0,2,8,12]),(1,[0,0,0,0,0,0,2,8,12,15]),(1,[0,0,0,0,0,0,2,8,12,12]),(1,[0,0,0,0,0,0,2,8,11]),(2,[0,0,0,0,0,0,2,8,11,12]),(1,[0,0,0,0,0,0,2,8,11,12,12]),(1,[0,0,0,0,0,0,2,6,8]),(1,[0,0,0,0,0,0,2,6,8,12]),(1,[0,0,0,0,0,0,2,6,8,11]),(1,[0,0,0,0,0,0,2,6,8,11,12]),(1,[0,0,0,0,0,0,2,5,8]),(2,[0,0,0,0,0,0,2,5,8,12]),(1,[0,0,0,0,0,0,2,5,8,12,12]),(1,[0,0,0,0,0,0,1,8,15]),(1,[0,0,0,0,0,0,1,8,12]),(1,[0,0,0,0,0,0,1,8,11]),(1,[0,0,0,0,0,0,1,8,11,12]),(1,[0,0,0,0,0,0,1,8,10,15]),(1,[0,0,0,0,0,0,1,8,10,12]),(1,[0,0,0,0,0,0,1,8,10,11]),(1,[0,0,0,0,0,0,1,8,10,11,12]),(1,[0,0,0,0,0,0,1,6,8]),(1,[0,0,0,0,0,0,1,6,8,11]),(1,[0,0,0,0,0,0,1,6,8,10]),(1,[0,0,0,0,0,0,1,6,8,10,11]),(1,[0,0,0,0,0,0,1,5,8]),(1,[0,0,0,0,0,0,1,5,8,12]),(1,[0,0,0,0,0,0,1,5,8,10]),(1,[0,0,0,0,0,0,1,5,8,10,12])]⟩
lemma starWheelHighRows012345Slice00Deep1Group6_coeff (v : Fin 16→ℝ) : starGroupRealCoeff (Function.update v 0 1) starWheelHighRows012345Slice00Deep1Group6=((v 8)*((v 11)+(v 12)+(v 15)+(v 5)+(v 6)+((v 11)*(v 12))+((v 11)*(v 6))+((v 12)*(v 5)))*(1+(v 1)+(v 10)+(v 12)+(v 13)+(v 2)+((v 7))^2+((v 1)*(v 10))+((v 10)*(v 12))+((v 12)*(v 2)))) := by
  simp [starWheelHighRows012345Slice00Deep1Group6,starGroupRealCoeff,starProd,Function.update] <;> ring
lemma starWheelHighRows012345Slice00Deep1Group6_angle (θ : Fin 6→ℝ) : starAngle θ starWheelHighRows012345Slice00Deep1Group6.angle=(θ 2) := by
  simp [starWheelHighRows012345Slice00Deep1Group6,starAngle] <;> ring
def starWheelHighRows012345Slice00Deep1Group7 : StarPhaseGroup := ⟨[(2,1),(4,1)],[(1,[0,0,0,0,0,0,8,9]),(1,[0,0,0,0,0,0,8,9,13]),(1,[0,0,0,0,0,0,8,9,12]),(1,[0,0,0,0,0,0,8,9,10]),(1,[0,0,0,0,0,0,8,9,10,12]),(1,[0,0,0,0,0,0,7,7,8,9]),(1,[0,0,0,0,0,0,2,8,9]),(1,[0,0,0,0,0,0,2,8,9,12]),(1,[0,0,0,0,0,0,1,8,9]),(1,[0,0,0,0,0,0,1,8,9,10])]⟩
lemma starWheelHighRows012345Slice00Deep1Group7_coeff (v : Fin 16→ℝ) : starGroupRealCoeff (Function.update v 0 1) starWheelHighRows012345Slice00Deep1Group7=((v 8)*(v 9)*(1+(v 1)+(v 10)+(v 12)+(v 13)+(v 2)+((v 7))^2+((v 1)*(v 10))+((v 10)*(v 12))+((v 12)*(v 2)))) := by
  simp [starWheelHighRows012345Slice00Deep1Group7,starGroupRealCoeff,starProd,Function.update] <;> ring
lemma starWheelHighRows012345Slice00Deep1Group7_angle (θ : Fin 6→ℝ) : starAngle θ starWheelHighRows012345Slice00Deep1Group7.angle=(θ 2)+(θ 4) := by
  simp [starWheelHighRows012345Slice00Deep1Group7,starAngle] <;> ring
def starWheelHighRows012345Slice00Deep1GroupList : List StarPhaseGroup := [starWheelHighRows012345Slice00Deep1Group0,starWheelHighRows012345Slice00Deep1Group1,starWheelHighRows012345Slice00Deep1Group2,starWheelHighRows012345Slice00Deep1Group3,starWheelHighRows012345Slice00Deep1Group4,starWheelHighRows012345Slice00Deep1Group5,starWheelHighRows012345Slice00Deep1Group6,starWheelHighRows012345Slice00Deep1Group7]
theorem starWheelHighRows012345Slice00Deep1GroupList_exact : starRawTransparentNormalize (starPhaseGroupsExpand starWheelHighRows012345Slice00Deep1GroupList) = starRawTransparentNormalize starWheelHighRows012345Slice00Deep1 := by decide +kernel
lemma starWheelHighRows012345Slice00Deep1_factored_gap (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starRawGap (Function.update v 0 1) θ starWheelHighRows012345Slice00Deep1 = (((starWheelSignedPhaseTerm (((v 8)*(v 9)*(1+(v 1)+(v 10)+(v 12)+(v 13)+(v 2)+((v 7))^2+((v 1)*(v 10))+((v 10)*(v 12))+((v 12)*(v 2))))) ((-(θ 2))+(-(θ 4)))+starWheelSignedPhaseTerm (((v 8)*((v 11)+(v 12)+(v 15)+(v 5)+(v 6)+((v 11)*(v 12))+((v 11)*(v 6))+((v 12)*(v 5)))*(1+(v 1)+(v 10)+(v 12)+(v 13)+(v 2)+((v 7))^2+((v 1)*(v 10))+((v 10)*(v 12))+((v 12)*(v 2))))) ((-(θ 2))))+(starWheelSignedPhaseTerm (((v 8)*(v 9)*(1+(v 1)+(v 10)+(v 12)+(v 13)+(v 2)+((v 7))^2+((v 1)*(v 10))+((v 10)*(v 12))+((v 12)*(v 2))))) ((-(θ 2))+(θ 4))+starWheelSignedPhaseTerm (((-1)*(v 9)*(1+((v 8))^2)*(1+(v 1)+(v 10)+(v 12)+(v 13)+(v 2)+((v 7))^2+((v 1)*(v 10))+((v 10)*(v 12))+((v 12)*(v 2))))) ((-(θ 4)))))+((starWheelSignedPhaseTerm (((-1)*(v 9)*(1+((v 8))^2)*(1+(v 1)+(v 10)+(v 12)+(v 13)+(v 2)+((v 7))^2+((v 1)*(v 10))+((v 10)*(v 12))+((v 12)*(v 2))))) ((θ 4))+starWheelSignedPhaseTerm (((v 8)*(v 9)*(1+(v 1)+(v 10)+(v 12)+(v 13)+(v 2)+((v 7))^2+((v 1)*(v 10))+((v 10)*(v 12))+((v 12)*(v 2))))) ((θ 2)+(-(θ 4))))+(starWheelSignedPhaseTerm (((v 8)*((v 11)+(v 12)+(v 15)+(v 5)+(v 6)+((v 11)*(v 12))+((v 11)*(v 6))+((v 12)*(v 5)))*(1+(v 1)+(v 10)+(v 12)+(v 13)+(v 2)+((v 7))^2+((v 1)*(v 10))+((v 10)*(v 12))+((v 12)*(v 2))))) ((θ 2))+starWheelSignedPhaseTerm (((v 8)*(v 9)*(1+(v 1)+(v 10)+(v 12)+(v 13)+(v 2)+((v 7))^2+((v 1)*(v 10))+((v 10)*(v 12))+((v 12)*(v 2))))) ((θ 2)+(θ 4))))) := by
  rw [←starWheelTransparentNormalize_gap (Function.update v 0 1) θ starWheelHighRows012345Slice00Deep1,←starWheelHighRows012345Slice00Deep1GroupList_exact,starWheelTransparentNormalize_gap]
  simp only [starWheelHighRows012345Slice00Deep1GroupList,starPhaseGroupsExpand_cons,starRawGap_append,starWheelSignedGroup_gap,starWheelHighRows012345Slice00Deep1Group0_coeff,starWheelHighRows012345Slice00Deep1Group1_coeff,starWheelHighRows012345Slice00Deep1Group2_coeff,starWheelHighRows012345Slice00Deep1Group3_coeff,starWheelHighRows012345Slice00Deep1Group4_coeff,starWheelHighRows012345Slice00Deep1Group5_coeff,starWheelHighRows012345Slice00Deep1Group6_coeff,starWheelHighRows012345Slice00Deep1Group7_coeff,starWheelHighRows012345Slice00Deep1Group0_angle,starWheelHighRows012345Slice00Deep1Group1_angle,starWheelHighRows012345Slice00Deep1Group2_angle,starWheelHighRows012345Slice00Deep1Group3_angle,starWheelHighRows012345Slice00Deep1Group4_angle,starWheelHighRows012345Slice00Deep1Group5_angle,starWheelHighRows012345Slice00Deep1Group6_angle,starWheelHighRows012345Slice00Deep1Group7_angle]
  simp [starPhaseGroupsExpand,starRawGap,starRawSum] <;> ring
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators

theorem starWheelHighGap012345Slice00Deep1 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2) (h2 : v 5*v 6=v 15+(v 9)^2) :
  starWheelSlice6Deep (starWheelHighLocal012345Matrix v 0) 0 0 1-starWheelSlice6Deep (starWheelHighLocal012345Matrix v θ) 0 0 1=starRawGap (Function.update v 0 1) θ starWheelHighRows012345Slice00Deep1 := by
  let Q2 : ℂ := ((-1)*((v 8:ℂ))^2*(1+(v 1:ℂ)+(v 12:ℂ))*(1+(v 10:ℂ)+(v 2:ℂ))*(((-1)*(v 11:ℂ))+((-1)*(v 12:ℂ))+((-1)*(v 5:ℂ))+((-1)*(v 6:ℂ))+((-1)*(v 11:ℂ)*(v 12:ℂ))+((-1)*(v 11:ℂ)*(v 6:ℂ))+((-1)*(v 12:ℂ)*(v 5:ℂ))+((-1)*(v 5:ℂ)*(v 6:ℂ))+((-1)*(v 9:ℂ)*phase (-(θ 4)))+((-1)*(v 9:ℂ)*phase (θ 4))+(phase (-(θ 4))*phase (θ 4)*((v 9:ℂ))^2)))
  let Q4 : ℂ := (((v 9:ℂ))^2*(1+(v 1:ℂ)+(v 12:ℂ))*(1+(v 10:ℂ)+(v 2:ℂ))*((-1)+((-1)*((v 8:ℂ))^2)+((v 8:ℂ)*phase (-(θ 2)))+((v 8:ℂ)*phase (θ 2))))
  let Q6 : ℂ := (((-2)*(v 9:ℂ))+((v 9:ℂ)*phase (-(θ 4)))+((v 9:ℂ)*phase (θ 4))+((-2)*(v 8:ℂ)*((v 9:ℂ))^2)+((-2)*(v 9:ℂ)*((v 8:ℂ))^2)+(2*(v 11:ℂ)*(v 8:ℂ))+(2*(v 12:ℂ)*(v 8:ℂ))+(2*(v 5:ℂ)*(v 8:ℂ))+(2*(v 6:ℂ)*(v 8:ℂ))+(4*(v 8:ℂ)*(v 9:ℂ))+((v 8:ℂ)*phase (-(θ 2))*((v 9:ℂ))^2)+((v 8:ℂ)*phase (θ 2)*((v 9:ℂ))^2)+((v 9:ℂ)*phase (-(θ 4))*((v 8:ℂ))^2)+((v 9:ℂ)*phase (θ 4)*((v 8:ℂ))^2)+((-1)*(v 11:ℂ)*(v 8:ℂ)*phase (-(θ 2)))+((-1)*(v 11:ℂ)*(v 8:ℂ)*phase (θ 2))+((-1)*(v 12:ℂ)*(v 8:ℂ)*phase (-(θ 2)))+((-1)*(v 12:ℂ)*(v 8:ℂ)*phase (θ 2))+((-1)*(v 5:ℂ)*(v 8:ℂ)*phase (-(θ 2)))+((-1)*(v 5:ℂ)*(v 8:ℂ)*phase (θ 2))+((-1)*(v 6:ℂ)*(v 8:ℂ)*phase (-(θ 2)))+((-1)*(v 6:ℂ)*(v 8:ℂ)*phase (θ 2))+(2*(v 11:ℂ)*(v 12:ℂ)*(v 8:ℂ))+(2*(v 11:ℂ)*(v 6:ℂ)*(v 8:ℂ))+(2*(v 12:ℂ)*(v 5:ℂ)*(v 8:ℂ))+(2*(v 5:ℂ)*(v 6:ℂ)*(v 8:ℂ))+((-1)*(v 11:ℂ)*(v 12:ℂ)*(v 8:ℂ)*phase (-(θ 2)))+((-1)*(v 11:ℂ)*(v 12:ℂ)*(v 8:ℂ)*phase (θ 2))+((-1)*(v 11:ℂ)*(v 6:ℂ)*(v 8:ℂ)*phase (-(θ 2)))+((-1)*(v 11:ℂ)*(v 6:ℂ)*(v 8:ℂ)*phase (θ 2))+((-1)*(v 12:ℂ)*(v 5:ℂ)*(v 8:ℂ)*phase (-(θ 2)))+((-1)*(v 12:ℂ)*(v 5:ℂ)*(v 8:ℂ)*phase (θ 2))+((-1)*(v 5:ℂ)*(v 6:ℂ)*(v 8:ℂ)*phase (-(θ 2)))+((-1)*(v 5:ℂ)*(v 6:ℂ)*(v 8:ℂ)*phase (θ 2))+((-1)*(v 8:ℂ)*(v 9:ℂ)*phase (-(θ 2))*phase (-(θ 4)))+((-1)*(v 8:ℂ)*(v 9:ℂ)*phase (-(θ 2))*phase (θ 4))+((-1)*(v 8:ℂ)*(v 9:ℂ)*phase (-(θ 4))*phase (θ 2))+((-1)*(v 8:ℂ)*(v 9:ℂ)*phase (θ 2)*phase (θ 4)))
  let Q8 : ℂ := ((-1)*(v 8:ℂ)*((-2)+phase (-(θ 2))+phase (θ 2))*(1+(v 1:ℂ)+(v 10:ℂ)+(v 12:ℂ)+(v 13:ℂ)+(v 2:ℂ)+((v 7:ℂ))^2+((v 1:ℂ)*(v 10:ℂ))+((v 10:ℂ)*(v 12:ℂ))+((v 12:ℂ)*(v 2:ℂ))))
  have G : starWheelSlice6Deep (starWheelHighLocal012345Matrix v 0) 0 0 1-starWheelSlice6Deep (starWheelHighLocal012345Matrix v θ) 0 0 1 = starRawGap (Function.update v 0 1) θ starWheelHighRows012345Slice00Deep1+Q2*(phase (θ 2)*phase (-(θ 2))-1)+Q4*(phase (θ 4)*phase (-(θ 4))-1)+Q6*((v 1:ℂ)*(v 2:ℂ)-(v 13:ℂ)-(v 7:ℂ)^2)+Q8*((v 5:ℂ)*(v 6:ℂ)-(v 15:ℂ)-(v 9:ℂ)^2) := by
    rw [starWheelHighRows012345Slice00Deep1_factored_gap]
    change ((-1:ℂ)^0)*(1+(v 1:ℂ)+(v 12:ℂ))*(((-1:ℂ)^0)*(1+(v 2:ℂ)+(v 10:ℂ))*(((-1:ℂ)^1)*(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(((1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*(1+(v 5:ℂ)+(v 11:ℂ))*(1+(v 6:ℂ)+(v 12:ℂ))-(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*(1-(v 9:ℂ)*phase ((0 : Fin 6→ℝ) 4))*(1-(v 9:ℂ)*phase (-((0 : Fin 6→ℝ) 4)))-((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*(1+(v 6:ℂ)+(v 12:ℂ))+((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(1-(v 9:ℂ)*phase ((0 : Fin 6→ℝ) 4))*(0)+(0)*(0)*(1-(v 9:ℂ)*phase (-((0 : Fin 6→ℝ) 4)))-(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(0)))))-(((-1:ℂ)^0)*(1+(v 1:ℂ)+(v 12:ℂ))*(((-1:ℂ)^0)*(1+(v 2:ℂ)+(v 10:ℂ))*(((-1:ℂ)^1)*(1-(v 8:ℂ)*phase (θ 2))*(((1-(v 8:ℂ)*phase (-(θ 2)))*(1+(v 5:ℂ)+(v 11:ℂ))*(1+(v 6:ℂ)+(v 12:ℂ))-(1-(v 8:ℂ)*phase (-(θ 2)))*(1-(v 9:ℂ)*phase (θ 4))*(1-(v 9:ℂ)*phase (-(θ 4)))-((v 11:ℂ)*phase (θ 3))*(0)*(1+(v 6:ℂ)+(v 12:ℂ))+((v 11:ℂ)*phase (θ 3))*(1-(v 9:ℂ)*phase (θ 4))*(0)+(0)*(0)*(1-(v 9:ℂ)*phase (-(θ 4)))-(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(0))))))=_
    simp [starWheelSignedPhaseTerm,Q2,Q4,Q6,Q8,phase_add,phase_zero,neg_add,neg_neg,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow] <;> push_cast <;> ring
  have R2 : phase (θ 2)*phase (-(θ 2))-1=0 := by rw [phase_unit,sub_self]
  have R4 : phase (θ 4)*phase (-(θ 4))-1=0 := by rw [phase_unit,sub_self]
  have Hc6 : (v 1:ℂ)*(v 2:ℂ)=(v 13:ℂ)+(v 7:ℂ)^2 := by exact_mod_cast h0
  have R6 : (v 1:ℂ)*(v 2:ℂ)-(v 13:ℂ)-(v 7:ℂ)^2=0 := by linear_combination Hc6
  have Hc8 : (v 5:ℂ)*(v 6:ℂ)=(v 15:ℂ)+(v 9:ℂ)^2 := by exact_mod_cast h2
  have R8 : (v 5:ℂ)*(v 6:ℂ)-(v 15:ℂ)-(v 9:ℂ)^2=0 := by linear_combination Hc8
  simpa only [R2,R4,R6,R8,mul_zero,add_zero,zero_add] using G
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
def starWheelHighRows012345Slice00Deep2 : List StarRawTerm := []
theorem starWheelHighGap012345Slice00Deep2 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2) (h2 : v 5*v 6=v 15+(v 9)^2) :
  starWheelSlice6Deep (starWheelHighLocal012345Matrix v 0) 0 0 2-starWheelSlice6Deep (starWheelHighLocal012345Matrix v θ) 0 0 2=starRawGap (Function.update v 0 1) θ starWheelHighRows012345Slice00Deep2 := by
  have G : starWheelSlice6Deep (starWheelHighLocal012345Matrix v 0) 0 0 2-starWheelSlice6Deep (starWheelHighLocal012345Matrix v θ) 0 0 2 = starRawGap (Function.update v 0 1) θ starWheelHighRows012345Slice00Deep2 := by
    change ((-1:ℂ)^0)*(1+(v 1:ℂ)+(v 12:ℂ))*(((-1:ℂ)^0)*(1+(v 2:ℂ)+(v 10:ℂ))*(((-1:ℂ)^2)*(0)*(((1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1+(v 6:ℂ)+(v 12:ℂ))-(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*(1-(v 9:ℂ)*phase ((0 : Fin 6→ℝ) 4))*(0)-(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1+(v 6:ℂ)+(v 12:ℂ))+(1+(v 4:ℂ)+(v 11:ℂ))*(1-(v 9:ℂ)*phase ((0 : Fin 6→ℝ) 4))*(0)+(0)*(0)*(0)-(0)*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(0)))))-(((-1:ℂ)^0)*(1+(v 1:ℂ)+(v 12:ℂ))*(((-1:ℂ)^0)*(1+(v 2:ℂ)+(v 10:ℂ))*(((-1:ℂ)^2)*(0)*(((1-(v 8:ℂ)*phase (-(θ 2)))*((v 11:ℂ)*phase (-(θ 3)))*(1+(v 6:ℂ)+(v 12:ℂ))-(1-(v 8:ℂ)*phase (-(θ 2)))*(1-(v 9:ℂ)*phase (θ 4))*(0)-(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1+(v 6:ℂ)+(v 12:ℂ))+(1+(v 4:ℂ)+(v 11:ℂ))*(1-(v 9:ℂ)*phase (θ 4))*(0)+(0)*(0)*(0)-(0)*((v 11:ℂ)*phase (-(θ 3)))*(0))))))=_
    simp [starWheelHighRows012345Slice00Deep2,starRawGap,starRawSum,starRawEval,starProd,starAngle,Function.update,phase_add,phase_zero,neg_add,neg_neg,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow] <;> push_cast <;> ring
  exact G
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
def starWheelHighRows012345Slice00Deep3 : List StarRawTerm := []
theorem starWheelHighGap012345Slice00Deep3 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2) (h2 : v 5*v 6=v 15+(v 9)^2) :
  starWheelSlice6Deep (starWheelHighLocal012345Matrix v 0) 0 0 3-starWheelSlice6Deep (starWheelHighLocal012345Matrix v θ) 0 0 3=starRawGap (Function.update v 0 1) θ starWheelHighRows012345Slice00Deep3 := by
  have G : starWheelSlice6Deep (starWheelHighLocal012345Matrix v 0) 0 0 3-starWheelSlice6Deep (starWheelHighLocal012345Matrix v θ) 0 0 3 = starRawGap (Function.update v 0 1) θ starWheelHighRows012345Slice00Deep3 := by
    change ((-1:ℂ)^0)*(1+(v 1:ℂ)+(v 12:ℂ))*(((-1:ℂ)^0)*(1+(v 2:ℂ)+(v 10:ℂ))*(((-1:ℂ)^3)*(0)*(((1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1-(v 9:ℂ)*phase (-((0 : Fin 6→ℝ) 4)))-(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*(1+(v 5:ℂ)+(v 11:ℂ))*(0)-(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1-(v 9:ℂ)*phase (-((0 : Fin 6→ℝ) 4)))+(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(0)+((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*(0)-((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(0)))))-(((-1:ℂ)^0)*(1+(v 1:ℂ)+(v 12:ℂ))*(((-1:ℂ)^0)*(1+(v 2:ℂ)+(v 10:ℂ))*(((-1:ℂ)^3)*(0)*(((1-(v 8:ℂ)*phase (-(θ 2)))*((v 11:ℂ)*phase (-(θ 3)))*(1-(v 9:ℂ)*phase (-(θ 4)))-(1-(v 8:ℂ)*phase (-(θ 2)))*(1+(v 5:ℂ)+(v 11:ℂ))*(0)-(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1-(v 9:ℂ)*phase (-(θ 4)))+(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(0)+((v 11:ℂ)*phase (θ 3))*(0)*(0)-((v 11:ℂ)*phase (θ 3))*((v 11:ℂ)*phase (-(θ 3)))*(0))))))=_
    simp [starWheelHighRows012345Slice00Deep3,starRawGap,starRawSum,starRawEval,starProd,starAngle,Function.update,phase_add,phase_zero,neg_add,neg_neg,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow] <;> push_cast <;> ring
  exact G
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
def starWheelHighRows012345Slice00Table : Fin 4→List StarRawTerm := ![starWheelHighRows012345Slice00Deep0,starWheelHighRows012345Slice00Deep1,starWheelHighRows012345Slice00Deep2,starWheelHighRows012345Slice00Deep3]
def starWheelHighRows012345Slice00 : List StarRawTerm := (List.ofFn starWheelHighRows012345Slice00Table).flatten
theorem starWheelHighGap012345Slice00 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2) (h2 : v 5*v 6=v 15+(v 9)^2) :
  starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 0 0-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 0 0=starRawGap (Function.update v 0 1) θ starWheelHighRows012345Slice00 := by
  have H (l : Fin 4) : starWheelSlice6Deep (starWheelHighLocal012345Matrix v 0) 0 0 l-starWheelSlice6Deep (starWheelHighLocal012345Matrix v θ) 0 0 l=starRawGap (Function.update v 0 1) θ (starWheelHighRows012345Slice00Table l) := by
    fin_cases l
    · exact starWheelHighGap012345Slice00Deep0 v θ h0 h1 h2
    · exact starWheelHighGap012345Slice00Deep1 v θ h0 h1 h2
    · exact starWheelHighGap012345Slice00Deep2 v θ h0 h1 h2
    · exact starWheelHighGap012345Slice00Deep3 v θ h0 h1 h2
  rw [starWheelSlice6Deep_eq,starWheelSlice6Deep_eq]
  simp_rw [←Finset.sum_sub_distrib,H]
  simp only [starWheelHighRows012345Slice00,starRawGap_finconcat]
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
def starWheelHighRows012345Slice01 : List StarRawTerm := [⟨-1,⟨[0,0,0,0,0,0,9,10,10],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,9,10,10],[(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,9,10,10,12],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,9,10,10,12],[(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,9,10,10,11],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,9,10,10,11],[(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,9,10,10,11,12],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,9,10,10,11,12],[(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,4,9,10,10],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,4,9,10,10],[(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,4,9,10,10,12],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,4,9,10,10,12],[(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,1,9,10,10],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,1,9,10,10],[(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,1,9,10,10,11],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,1,9,10,10,11],[(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,1,4,9,10,10],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,1,4,9,10,10],[(4,1) ]⟩⟩]
theorem starWheelHighGap012345Slice01 (v : Fin 16→ℝ) (θ : Fin 6→ℝ)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) :
    starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 0 1-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 0 1 =
      starRawGap (Function.update v 0 1) θ starWheelHighRows012345Slice01 := by
  let Q1 : ℂ := ((-1)*((v 10:ℂ))^2*(1+(v 1:ℂ)+(v 12:ℂ))*(((-1)*(v 11:ℂ))+((-1)*(v 12:ℂ))+((-1)*(v 5:ℂ))+((-1)*(v 6:ℂ))+((-1)*((v 11:ℂ))^2)+((-1)*(v 11:ℂ)*(v 4:ℂ))+((-1)*(v 11:ℂ)*(v 5:ℂ))+((-1)*(v 12:ℂ)*(v 4:ℂ))+((-1)*(v 12:ℂ)*(v 5:ℂ))+((-1)*(v 12:ℂ)*((v 11:ℂ))^2)+((-1)*(v 4:ℂ)*(v 5:ℂ))+((-1)*(v 4:ℂ)*(v 6:ℂ))+((-1)*(v 5:ℂ)*(v 6:ℂ))+((-1)*(v 6:ℂ)*((v 11:ℂ))^2)+((-1)*(v 9:ℂ)*phase (-(θ 4)))+((-1)*(v 9:ℂ)*phase (θ 4))+((-2)*(v 11:ℂ)*(v 12:ℂ))+((-2)*(v 11:ℂ)*(v 6:ℂ))+(phase (-(θ 3))*phase (θ 3)*((v 11:ℂ))^2)+(phase (-(θ 4))*phase (θ 4)*((v 9:ℂ))^2)+((-1)*(v 11:ℂ)*(v 12:ℂ)*(v 4:ℂ))+((-1)*(v 11:ℂ)*(v 12:ℂ)*(v 5:ℂ))+((-1)*(v 11:ℂ)*(v 4:ℂ)*(v 6:ℂ))+((-1)*(v 11:ℂ)*(v 5:ℂ)*(v 6:ℂ))+((-1)*(v 11:ℂ)*(v 9:ℂ)*phase (-(θ 4)))+((-1)*(v 11:ℂ)*(v 9:ℂ)*phase (θ 4))+((-1)*(v 12:ℂ)*(v 4:ℂ)*(v 5:ℂ))+((-1)*(v 4:ℂ)*(v 5:ℂ)*(v 6:ℂ))+((-1)*(v 4:ℂ)*(v 9:ℂ)*phase (-(θ 4)))+((-1)*(v 4:ℂ)*(v 9:ℂ)*phase (θ 4))+((v 11:ℂ)*phase (-(θ 4))*phase (θ 4)*((v 9:ℂ))^2)+((v 12:ℂ)*phase (-(θ 3))*phase (θ 3)*((v 11:ℂ))^2)+((v 4:ℂ)*phase (-(θ 4))*phase (θ 4)*((v 9:ℂ))^2)+((v 6:ℂ)*phase (-(θ 3))*phase (θ 3)*((v 11:ℂ))^2)))
  let Q3 : ℂ := ((-1)*((v 10:ℂ))^2*((v 11:ℂ))^2*(1+(v 1:ℂ)+(v 12:ℂ))*(1+(v 12:ℂ)+(v 6:ℂ)))
  let Q4 : ℂ := ((-1)*((v 10:ℂ))^2*((v 9:ℂ))^2*(1+(v 1:ℂ)+(v 12:ℂ))*(1+(v 11:ℂ)+(v 4:ℂ)))
  have G : starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 0 1-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 0 1 = starRawGap (Function.update v 0 1) θ starWheelHighRows012345Slice01+Q1*(phase (θ 1)*phase (-(θ 1))-1)+Q3*(phase (θ 3)*phase (-(θ 3))-1)+Q4*(phase (θ 4)*phase (-(θ 4))-1) := by
    change ((-1:ℂ)^0)*(1+(v 1:ℂ)+(v 12:ℂ))*(((-1:ℂ)^1)*((v 10:ℂ)*phase ((0 : Fin 6→ℝ) 1))*((((v 10:ℂ)*phase (-((0 : Fin 6→ℝ) 1)))*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(1+(v 6:ℂ)+(v 12:ℂ))-((v 10:ℂ)*phase (-((0 : Fin 6→ℝ) 1)))*(1+(v 4:ℂ)+(v 11:ℂ))*(1-(v 9:ℂ)*phase ((0 : Fin 6→ℝ) 4))*(1-(v 9:ℂ)*phase (-((0 : Fin 6→ℝ) 4)))-((v 10:ℂ)*phase (-((0 : Fin 6→ℝ) 1)))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1+(v 6:ℂ)+(v 12:ℂ))+((v 10:ℂ)*phase (-((0 : Fin 6→ℝ) 1)))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(1-(v 9:ℂ)*phase ((0 : Fin 6→ℝ) 4))*(0)+((v 10:ℂ)*phase (-((0 : Fin 6→ℝ) 1)))*(0)*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1-(v 9:ℂ)*phase (-((0 : Fin 6→ℝ) 4)))-((v 10:ℂ)*phase (-((0 : Fin 6→ℝ) 1)))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(0)-(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(1+(v 6:ℂ)+(v 12:ℂ))+(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(0)*(1-(v 9:ℂ)*phase ((0 : Fin 6→ℝ) 4))*(1-(v 9:ℂ)*phase (-((0 : Fin 6→ℝ) 4)))+(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*(1+(v 6:ℂ)+(v 12:ℂ))-(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(1-(v 9:ℂ)*phase ((0 : Fin 6→ℝ) 4))*(0)-(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(0)*(0)*(1-(v 9:ℂ)*phase (-((0 : Fin 6→ℝ) 4)))+(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(0)+(0)*(0)*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1+(v 6:ℂ)+(v 12:ℂ))-(0)*(0)*(1-(v 9:ℂ)*phase ((0 : Fin 6→ℝ) 4))*(0)-(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1+(v 6:ℂ)+(v 12:ℂ))+(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(1-(v 9:ℂ)*phase ((0 : Fin 6→ℝ) 4))*(0)+(0)*(0)*(0)*(0)-(0)*(0)*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(0)-(0)*(0)*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1-(v 9:ℂ)*phase (-((0 : Fin 6→ℝ) 4)))+(0)*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(0)+(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1-(v 9:ℂ)*phase (-((0 : Fin 6→ℝ) 4)))-(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(0)-(0)*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*(0)+(0)*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(0))))-(((-1:ℂ)^0)*(1+(v 1:ℂ)+(v 12:ℂ))*(((-1:ℂ)^1)*((v 10:ℂ)*phase (θ 1))*((((v 10:ℂ)*phase (-(θ 1)))*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(1+(v 6:ℂ)+(v 12:ℂ))-((v 10:ℂ)*phase (-(θ 1)))*(1+(v 4:ℂ)+(v 11:ℂ))*(1-(v 9:ℂ)*phase (θ 4))*(1-(v 9:ℂ)*phase (-(θ 4)))-((v 10:ℂ)*phase (-(θ 1)))*((v 11:ℂ)*phase (θ 3))*((v 11:ℂ)*phase (-(θ 3)))*(1+(v 6:ℂ)+(v 12:ℂ))+((v 10:ℂ)*phase (-(θ 1)))*((v 11:ℂ)*phase (θ 3))*(1-(v 9:ℂ)*phase (θ 4))*(0)+((v 10:ℂ)*phase (-(θ 1)))*(0)*((v 11:ℂ)*phase (-(θ 3)))*(1-(v 9:ℂ)*phase (-(θ 4)))-((v 10:ℂ)*phase (-(θ 1)))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(0)-(1-(v 8:ℂ)*phase (θ 2))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(1+(v 6:ℂ)+(v 12:ℂ))+(1-(v 8:ℂ)*phase (θ 2))*(0)*(1-(v 9:ℂ)*phase (θ 4))*(1-(v 9:ℂ)*phase (-(θ 4)))+(1-(v 8:ℂ)*phase (θ 2))*((v 11:ℂ)*phase (θ 3))*(0)*(1+(v 6:ℂ)+(v 12:ℂ))-(1-(v 8:ℂ)*phase (θ 2))*((v 11:ℂ)*phase (θ 3))*(1-(v 9:ℂ)*phase (θ 4))*(0)-(1-(v 8:ℂ)*phase (θ 2))*(0)*(0)*(1-(v 9:ℂ)*phase (-(θ 4)))+(1-(v 8:ℂ)*phase (θ 2))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(0)+(0)*(0)*((v 11:ℂ)*phase (-(θ 3)))*(1+(v 6:ℂ)+(v 12:ℂ))-(0)*(0)*(1-(v 9:ℂ)*phase (θ 4))*(0)-(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1+(v 6:ℂ)+(v 12:ℂ))+(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(1-(v 9:ℂ)*phase (θ 4))*(0)+(0)*(0)*(0)*(0)-(0)*(0)*((v 11:ℂ)*phase (-(θ 3)))*(0)-(0)*(0)*((v 11:ℂ)*phase (-(θ 3)))*(1-(v 9:ℂ)*phase (-(θ 4)))+(0)*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(0)+(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1-(v 9:ℂ)*phase (-(θ 4)))-(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(0)-(0)*((v 11:ℂ)*phase (θ 3))*(0)*(0)+(0)*((v 11:ℂ)*phase (θ 3))*((v 11:ℂ)*phase (-(θ 3)))*(0))))) = _
    simp [starWheelHighRows012345Slice01,Q1,Q3,Q4,starRawGap,starRawSum,starRawEval,starProd,starAngle,Function.update,phase_add,phase_zero,neg_add,neg_neg,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow] <;> push_cast <;> ring
  have R1 : phase (θ 1)*phase (-(θ 1))-1=0 := by rw [phase_unit,sub_self]
  have R3 : phase (θ 3)*phase (-(θ 3))-1=0 := by rw [phase_unit,sub_self]
  have R4 : phase (θ 4)*phase (-(θ 4))-1=0 := by rw [phase_unit,sub_self]
  simpa only [R1,R3,R4,mul_zero,add_zero,zero_add] using G
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
theorem starWheelHighZero012345Slice02 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 0 2-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 0 2=0 := by
  simp [starWheelSlice6,starWheelSlice5,starWheelHighLocal012345Matrix,Matrix.submatrix_apply,Fin.succAbove,Fin.succ]
theorem starWheelHighZero012345Slice03 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 0 3-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 0 3=0 := by
  simp [starWheelSlice6,starWheelSlice5,starWheelHighLocal012345Matrix,Matrix.submatrix_apply,Fin.succAbove,Fin.succ]
theorem starWheelHighZero012345Slice04 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 0 4-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 0 4=0 := by
  simp [starWheelSlice6,starWheelSlice5,starWheelHighLocal012345Matrix,Matrix.submatrix_apply,Fin.succAbove,Fin.succ]
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
def starWheelHighRows012345Row0 : Fin 5→List StarRawTerm := ![starWheelHighRows012345Slice00,starWheelHighRows012345Slice01,[],[],[]]
theorem starWheelHighGap012345Row0 (v : Fin 16→ℝ) (θ : Fin 6→ℝ)
  (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2) (h2 : v 5*v 6=v 15+(v 9)^2) (k : Fin 5) :
  starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 0 k-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 0 k=starRawGap (Function.update v 0 1) θ (starWheelHighRows012345Row0 k) := by
  fin_cases k
  · exact starWheelHighGap012345Slice00 v θ h0 h1 h2
  · exact starWheelHighGap012345Slice01 v θ h0 h1 h2
  · change starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 0 2-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 0 2=starRawGap (Function.update v 0 1) θ []
    simpa [starRawGap,starRawSum] using starWheelHighZero012345Slice02 v θ
  · change starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 0 3-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 0 3=starRawGap (Function.update v 0 1) θ []
    simpa [starRawGap,starRawSum] using starWheelHighZero012345Slice03 v θ
  · change starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 0 4-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 0 4=starRawGap (Function.update v 0 1) θ []
    simpa [starRawGap,starRawSum] using starWheelHighZero012345Slice04 v θ
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
def starWheelHighCanonical012345Chunk0 : List StarRawTerm := [⟨2,⟨[0,0,0,0,0,0,1,3,9],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,3,9,10],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,3,9,10,11],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,3,9,11],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,4,9],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,1,4,9,10],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,5,8],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,5,8,10],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,5,8,10,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,5,8,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,6,8],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,6,8,10],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,6,8,10,11],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,6,8,11],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,8,9],[(0,0),(1,0),(2,1),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,8,9],[(0,0),(1,0),(2,1),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,8,9,10],[(0,0),(1,0),(2,1),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,8,9,10],[(0,0),(1,0),(2,1),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,8,10,11],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,8,10,11,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,8,10,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,8,10,15],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,8,11],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,8,11,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,8,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,8,15],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,9,10],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,1,9,10,11],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,9,10,14],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,9,11],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,9,14],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,3,9],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,3,9,11],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,3,9,11,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,3,9,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,4,9],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,4,9,10],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,4,9,10,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,4,9,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,5,8],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,2,5,8,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,5,8,12,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,6,8],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,6,8,11],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,6,8,11,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,6,8,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,8,9],[(0,0),(1,0),(2,1),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,8,9],[(0,0),(1,0),(2,1),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,8,9,12],[(0,0),(1,0),(2,1),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,8,9,12],[(0,0),(1,0),(2,1),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,8,11],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,2,8,11,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,8,11,12,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,8,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,8,12,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,8,12,15],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,8,15],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,9,10],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,9,10,11],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,9,10,11,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,9,10,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,9,11],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,9,11,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,9,12,14],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,9,14],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,7,7,9],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,7,7,9,11],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,9],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,9,10],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,9,10,11],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,9,10,11,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,9,10,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,9,11],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,9,11,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,9,11,13],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,9,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,9,13],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,7,7,9],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,7,7,9,10],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,9],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,4,9,10],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,4,9,10,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,9,10,13],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,9,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,9,13],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,7,8],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,7,8,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,8],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,8,10],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,5,8,10,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,8,10,12,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,5,8,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,8,12,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,8,12,13],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,8,13],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,7,7,8],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,7,7,8,11],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,8],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,8,10],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,8,10,11],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,8,10,11,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,8,10,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,8,11],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,8,11,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,8,11,13],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,8,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,8,13],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,7,8,9],[(0,0),(1,0),(2,1),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,7,8,9],[(0,0),(1,0),(2,1),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,7,8,11],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,7,8,11,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,7,8,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,7,8,15],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,7,9,10],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,7,9,10,11],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,7,9,11],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,7,9,14],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,9],[(0,0),(1,0),(2,1),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,9],[(0,0),(1,0),(2,1),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,9,10],[(0,0),(1,0),(2,1),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,9,10],[(0,0),(1,0),(2,1),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,9,10,12],[(0,0),(1,0),(2,1),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,9,10,12],[(0,0),(1,0),(2,1),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,9,12],[(0,0),(1,0),(2,1),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,9,12],[(0,0),(1,0),(2,1),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,9,13],[(0,0),(1,0),(2,1),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,9,13],[(0,0),(1,0),(2,1),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,10,11],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,8,10,11,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,10,11,12,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,10,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,10,12,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,10,12,15],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,10,15],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,11],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,8,11,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,11,12,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,11,12,13],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,11,13],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,12,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,12,13],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,12,15],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,13,15],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,15],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,10],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,9,10,11],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,9,10,11,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,10,11,13],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,10,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,10,12,14],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,10,13],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,10,14],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,11],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,11,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,11,13],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,12,14],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,13,14],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,14],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩]
theorem starWheelHighCanonical012345Chunk0_exact : starRawScalarNormalize (starPhaseGroupsExpand (starWheelCanonicalGroups (List.ofFn (starWheelHighRows012345Row0)).flatten))=starWheelHighCanonical012345Chunk0 := by decide +kernel
theorem starWheelHighCanonical012345Chunk0_gap_re (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
 (starRawGap v θ (List.ofFn (starWheelHighRows012345Row0)).flatten).re=(starRawGap v θ starWheelHighCanonical012345Chunk0).re := starWheelCanonical_eq_of_normalized v θ _ _ starWheelHighCanonical012345Chunk0_exact
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent
def starWheelHighRows012345Slice10Deep0 : List StarRawTerm := [⟨-1,⟨[0,0,0,0,0,0,9],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,9],[(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,9,14],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,9,14],[(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,9,11],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,9,11],[(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,9,10],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,9,10],[(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,9,10,11],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,9,10,11],[(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,8,9],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,8,9],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,15],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,15],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,14,15],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,14,15],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,12],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,12],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,12,14],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,12,14],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,11],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,11],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,11,15],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,11,15],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,11,14],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,11,14],[(0,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,11,12],[(0,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,11,12],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,11,12,14],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,11,12,14],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,10,15],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,10,15],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,10,12],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,10,12],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,10,11],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,10,11],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,10,11,15],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,10,11,15],[(0,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,10,11,12],[(0,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,10,11,12],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,9],[(0,-1),(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,9],[(0,-1),(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,9],[(0,1),(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,9],[(0,1),(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,9,14],[(0,-1),(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,9,14],[(0,-1),(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,9,14],[(0,1),(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,9,14],[(0,1),(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,9,11],[(0,-1),(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,9,11],[(0,-1),(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,9,11],[(0,1),(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,9,11],[(0,1),(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,9,10],[(0,-1),(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,9,10],[(0,-1),(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,9,10],[(0,1),(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,9,10],[(0,1),(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,9,10,11],[(0,-1),(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,9,10,11],[(0,-1),(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,9,10,11],[(0,1),(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,9,10,11],[(0,1),(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,8,15],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,8,15],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,8,12],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,8,12],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,8,11],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,8,11],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,8,11,12],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,8,11,12],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,8,9],[(0,-1),(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,8,9],[(0,-1),(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,8,9],[(0,1),(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,8,9],[(0,1),(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,7,9],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,7,9],[(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,7,9,14],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,7,9,14],[(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,7,9,11],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,7,9,11],[(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,7,9,10],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,7,9,10],[(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,7,9,10,11],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,7,9,10,11],[(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,7,8,8,9],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,7,8,8,9],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,6,7],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,6,7],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,6,7,14],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,6,7,14],[(0,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,7,11],[(0,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,7,11],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,6,7,11,14],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,6,7,11,14],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,6,7,10],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,6,7,10],[(0,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,7,10,11],[(0,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,7,10,11],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,6,7,8,8],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,6,7,8,8],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,6,7,8,8,11],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,6,7,8,8,11],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,7],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,7],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,7,14],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,7,14],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,7,12],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,7,12],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,7,12,14],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,7,12,14],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,7,11],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,7,11],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,7,11,12],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,7,11,12],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,7,10],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,7,10],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,7,10,12],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,7,10,12],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,7,10,11],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,7,10,11],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,7,10,11,12],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,7,10,11,12],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,7,8,8],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,7,8,8],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,7,8,8,12],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,7,8,8,12],[(0,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,4,9],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,4,9],[(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,4,9,10],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,4,9,10],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,7,15],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,7,15],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,7,12],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,7,12],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,7,11],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,7,11],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,7,11,12],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,7,11,12],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,7,10,15],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,7,10,15],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,7,10,12],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,7,10,12],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,7,10,11],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,7,10,11],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,7,10,11,12],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,7,10,11,12],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,7,9],[(0,-1),(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,7,9],[(0,-1),(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,7,9],[(0,1),(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,7,9],[(0,1),(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,7,9,10],[(0,-1),(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,7,9,10],[(0,-1),(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,7,9,10],[(0,1),(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,7,9,10],[(0,1),(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,4,7,7,9],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,4,7,7,9],[(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,4,7,7,9,10],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,4,7,7,9,10],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,6,7],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,6,7],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,6,7,11],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,6,7,11],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,6,7,10],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,6,7,10],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,6,7,10,11],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,6,7,10,11],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,5,7],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,5,7],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,5,7,12],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,5,7,12],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,5,7,10],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,5,7,10],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,5,7,10,12],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,5,7,10,12],[(0,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,3,9],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,3,9],[(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,3,9,11],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,3,9,11],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,7,15],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,7,15],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,7,12],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,7,12],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,7,11],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,7,11],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,7,11,15],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,7,11,15],[(0,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,7,11,12],[(0,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,7,11,12],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,7,9],[(0,-1),(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,7,9],[(0,-1),(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,7,9],[(0,1),(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,7,9],[(0,1),(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,7,9,11],[(0,-1),(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,7,9,11],[(0,-1),(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,7,9,11],[(0,1),(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,7,9,11],[(0,1),(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,3,7,7,9],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,3,7,7,9],[(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,3,7,7,9,11],[(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,3,7,7,9,11],[(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,6,7],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,6,7],[(0,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,6,7,11],[(0,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,6,7,11],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,5,7],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,5,7],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,5,7,12],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,5,7,12],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,5,7,11],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,5,7,11],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,5,7,11,12],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,5,7,11,12],[(0,1) ]⟩⟩]
def starWheelHighRows012345Slice10Deep0Group0 : StarPhaseGroup := ⟨[(0,-1),(4,-1)],[(1,[0,0,0,0,0,0,7,9]),(1,[0,0,0,0,0,0,7,9,14]),(1,[0,0,0,0,0,0,7,9,11]),(1,[0,0,0,0,0,0,7,9,10]),(1,[0,0,0,0,0,0,7,9,10,11]),(1,[0,0,0,0,0,0,7,8,8,9]),(1,[0,0,0,0,0,0,4,7,9]),(1,[0,0,0,0,0,0,4,7,9,10]),(1,[0,0,0,0,0,0,3,7,9]),(1,[0,0,0,0,0,0,3,7,9,11])]⟩
lemma starWheelHighRows012345Slice10Deep0Group0_coeff (v : Fin 16→ℝ) : starGroupRealCoeff (Function.update v 0 1) starWheelHighRows012345Slice10Deep0Group0=((v 7)*(v 9)*(1+(v 10)+(v 11)+(v 14)+(v 3)+(v 4)+((v 8))^2+((v 10)*(v 11))+((v 10)*(v 4))+((v 11)*(v 3)))) := by
  simp [starWheelHighRows012345Slice10Deep0Group0,starGroupRealCoeff,starProd,Function.update] <;> ring
lemma starWheelHighRows012345Slice10Deep0Group0_angle (θ : Fin 6→ℝ) : starAngle θ starWheelHighRows012345Slice10Deep0Group0.angle=(-(θ 0))+(-(θ 4)) := by
  simp [starWheelHighRows012345Slice10Deep0Group0,starAngle] <;> ring
def starWheelHighRows012345Slice10Deep0Group1 : StarPhaseGroup := ⟨[(0,-1)],[(1,[0,0,0,0,0,0,7,15]),(1,[0,0,0,0,0,0,7,14,15]),(1,[0,0,0,0,0,0,7,12]),(1,[0,0,0,0,0,0,7,12,14]),(1,[0,0,0,0,0,0,7,11]),(1,[0,0,0,0,0,0,7,11,15]),(1,[0,0,0,0,0,0,7,11,14]),(2,[0,0,0,0,0,0,7,11,12]),(1,[0,0,0,0,0,0,7,11,12,14]),(1,[0,0,0,0,0,0,7,10,15]),(1,[0,0,0,0,0,0,7,10,12]),(1,[0,0,0,0,0,0,7,10,11]),(1,[0,0,0,0,0,0,7,10,11,15]),(2,[0,0,0,0,0,0,7,10,11,12]),(1,[0,0,0,0,0,0,7,8,8,15]),(1,[0,0,0,0,0,0,7,8,8,12]),(1,[0,0,0,0,0,0,7,8,8,11]),(1,[0,0,0,0,0,0,7,8,8,11,12]),(1,[0,0,0,0,0,0,6,7]),(1,[0,0,0,0,0,0,6,7,14]),(2,[0,0,0,0,0,0,6,7,11]),(1,[0,0,0,0,0,0,6,7,11,14]),(1,[0,0,0,0,0,0,6,7,10]),(2,[0,0,0,0,0,0,6,7,10,11]),(1,[0,0,0,0,0,0,6,7,8,8]),(1,[0,0,0,0,0,0,6,7,8,8,11]),(1,[0,0,0,0,0,0,5,7]),(1,[0,0,0,0,0,0,5,7,14]),(1,[0,0,0,0,0,0,5,7,12]),(1,[0,0,0,0,0,0,5,7,12,14]),(1,[0,0,0,0,0,0,5,7,11]),(1,[0,0,0,0,0,0,5,7,11,12]),(1,[0,0,0,0,0,0,5,7,10]),(1,[0,0,0,0,0,0,5,7,10,12]),(1,[0,0,0,0,0,0,5,7,10,11]),(1,[0,0,0,0,0,0,5,7,10,11,12]),(1,[0,0,0,0,0,0,5,7,8,8]),(1,[0,0,0,0,0,0,5,7,8,8,12]),(1,[0,0,0,0,0,0,4,7,15]),(1,[0,0,0,0,0,0,4,7,12]),(1,[0,0,0,0,0,0,4,7,11]),(1,[0,0,0,0,0,0,4,7,11,12]),(1,[0,0,0,0,0,0,4,7,10,15]),(1,[0,0,0,0,0,0,4,7,10,12]),(1,[0,0,0,0,0,0,4,7,10,11]),(1,[0,0,0,0,0,0,4,7,10,11,12]),(1,[0,0,0,0,0,0,4,6,7]),(1,[0,0,0,0,0,0,4,6,7,11]),(1,[0,0,0,0,0,0,4,6,7,10]),(1,[0,0,0,0,0,0,4,6,7,10,11]),(1,[0,0,0,0,0,0,4,5,7]),(1,[0,0,0,0,0,0,4,5,7,12]),(1,[0,0,0,0,0,0,4,5,7,10]),(1,[0,0,0,0,0,0,4,5,7,10,12]),(1,[0,0,0,0,0,0,3,7,15]),(1,[0,0,0,0,0,0,3,7,12]),(1,[0,0,0,0,0,0,3,7,11]),(1,[0,0,0,0,0,0,3,7,11,15]),(2,[0,0,0,0,0,0,3,7,11,12]),(1,[0,0,0,0,0,0,3,6,7]),(2,[0,0,0,0,0,0,3,6,7,11]),(1,[0,0,0,0,0,0,3,5,7]),(1,[0,0,0,0,0,0,3,5,7,12]),(1,[0,0,0,0,0,0,3,5,7,11]),(1,[0,0,0,0,0,0,3,5,7,11,12])]⟩
lemma starWheelHighRows012345Slice10Deep0Group1_coeff (v : Fin 16→ℝ) : starGroupRealCoeff (Function.update v 0 1) starWheelHighRows012345Slice10Deep0Group1=((v 7)*((v 11)+(v 12)+(v 15)+(v 5)+(v 6)+((v 10)*(v 11))+((v 10)*(v 12))+((v 10)*(v 15))+((v 10)*(v 5))+((v 10)*(v 6))+((v 11)*(v 14))+((v 11)*(v 15))+((v 11)*(v 3))+((v 11)*(v 4))+((v 11)*(v 5))+((v 11)*((v 8))^2)+((v 12)*(v 14))+((v 12)*(v 3))+((v 12)*(v 4))+((v 12)*(v 5))+((v 12)*((v 8))^2)+((v 14)*(v 15))+((v 14)*(v 5))+((v 14)*(v 6))+((v 15)*(v 3))+((v 15)*(v 4))+((v 15)*((v 8))^2)+((v 3)*(v 5))+((v 3)*(v 6))+((v 4)*(v 5))+((v 4)*(v 6))+((v 5)*((v 8))^2)+((v 6)*((v 8))^2)+(2*(v 11)*(v 12))+(2*(v 11)*(v 6))+((v 10)*(v 11)*(v 15))+((v 10)*(v 11)*(v 4))+((v 10)*(v 11)*(v 5))+((v 10)*(v 12)*(v 4))+((v 10)*(v 12)*(v 5))+((v 10)*(v 15)*(v 4))+((v 10)*(v 4)*(v 5))+((v 10)*(v 4)*(v 6))+((v 11)*(v 12)*(v 14))+((v 11)*(v 12)*(v 4))+((v 11)*(v 12)*(v 5))+((v 11)*(v 12)*((v 8))^2)+((v 11)*(v 14)*(v 6))+((v 11)*(v 15)*(v 3))+((v 11)*(v 3)*(v 5))+((v 11)*(v 4)*(v 6))+((v 11)*(v 6)*((v 8))^2)+((v 12)*(v 14)*(v 5))+((v 12)*(v 3)*(v 5))+((v 12)*(v 4)*(v 5))+((v 12)*(v 5)*((v 8))^2)+(2*(v 10)*(v 11)*(v 12))+(2*(v 10)*(v 11)*(v 6))+(2*(v 11)*(v 12)*(v 3))+(2*(v 11)*(v 3)*(v 6))+((v 10)*(v 11)*(v 12)*(v 4))+((v 10)*(v 11)*(v 12)*(v 5))+((v 10)*(v 11)*(v 4)*(v 6))+((v 10)*(v 12)*(v 4)*(v 5))+((v 11)*(v 12)*(v 3)*(v 5)))) := by
  simp [starWheelHighRows012345Slice10Deep0Group1,starGroupRealCoeff,starProd,Function.update] <;> ring
lemma starWheelHighRows012345Slice10Deep0Group1_angle (θ : Fin 6→ℝ) : starAngle θ starWheelHighRows012345Slice10Deep0Group1.angle=(-(θ 0)) := by
  simp [starWheelHighRows012345Slice10Deep0Group1,starAngle] <;> ring
def starWheelHighRows012345Slice10Deep0Group2 : StarPhaseGroup := ⟨[(0,-1),(4,1)],[(1,[0,0,0,0,0,0,7,9]),(1,[0,0,0,0,0,0,7,9,14]),(1,[0,0,0,0,0,0,7,9,11]),(1,[0,0,0,0,0,0,7,9,10]),(1,[0,0,0,0,0,0,7,9,10,11]),(1,[0,0,0,0,0,0,7,8,8,9]),(1,[0,0,0,0,0,0,4,7,9]),(1,[0,0,0,0,0,0,4,7,9,10]),(1,[0,0,0,0,0,0,3,7,9]),(1,[0,0,0,0,0,0,3,7,9,11])]⟩
lemma starWheelHighRows012345Slice10Deep0Group2_coeff (v : Fin 16→ℝ) : starGroupRealCoeff (Function.update v 0 1) starWheelHighRows012345Slice10Deep0Group2=((v 7)*(v 9)*(1+(v 10)+(v 11)+(v 14)+(v 3)+(v 4)+((v 8))^2+((v 10)*(v 11))+((v 10)*(v 4))+((v 11)*(v 3)))) := by
  simp [starWheelHighRows012345Slice10Deep0Group2,starGroupRealCoeff,starProd,Function.update] <;> ring
lemma starWheelHighRows012345Slice10Deep0Group2_angle (θ : Fin 6→ℝ) : starAngle θ starWheelHighRows012345Slice10Deep0Group2.angle=(-(θ 0))+(θ 4) := by
  simp [starWheelHighRows012345Slice10Deep0Group2,starAngle] <;> ring
def starWheelHighRows012345Slice10Deep0Group3 : StarPhaseGroup := ⟨[(4,-1)],[(-1,[0,0,0,0,0,0,9]),(-1,[0,0,0,0,0,0,9,14]),(-1,[0,0,0,0,0,0,9,11]),(-1,[0,0,0,0,0,0,9,10]),(-1,[0,0,0,0,0,0,9,10,11]),(-1,[0,0,0,0,0,0,8,8,9]),(-1,[0,0,0,0,0,0,7,7,9]),(-1,[0,0,0,0,0,0,7,7,9,14]),(-1,[0,0,0,0,0,0,7,7,9,11]),(-1,[0,0,0,0,0,0,7,7,9,10]),(-1,[0,0,0,0,0,0,7,7,9,10,11]),(-1,[0,0,0,0,0,0,7,7,8,8,9]),(-1,[0,0,0,0,0,0,4,9]),(-1,[0,0,0,0,0,0,4,9,10]),(-1,[0,0,0,0,0,0,4,7,7,9]),(-1,[0,0,0,0,0,0,4,7,7,9,10]),(-1,[0,0,0,0,0,0,3,9]),(-1,[0,0,0,0,0,0,3,9,11]),(-1,[0,0,0,0,0,0,3,7,7,9]),(-1,[0,0,0,0,0,0,3,7,7,9,11])]⟩
lemma starWheelHighRows012345Slice10Deep0Group3_coeff (v : Fin 16→ℝ) : starGroupRealCoeff (Function.update v 0 1) starWheelHighRows012345Slice10Deep0Group3=((-1)*(v 9)*(1+((v 7))^2)*(1+(v 10)+(v 11)+(v 14)+(v 3)+(v 4)+((v 8))^2+((v 10)*(v 11))+((v 10)*(v 4))+((v 11)*(v 3)))) := by
  simp [starWheelHighRows012345Slice10Deep0Group3,starGroupRealCoeff,starProd,Function.update] <;> ring
lemma starWheelHighRows012345Slice10Deep0Group3_angle (θ : Fin 6→ℝ) : starAngle θ starWheelHighRows012345Slice10Deep0Group3.angle=(-(θ 4)) := by
  simp [starWheelHighRows012345Slice10Deep0Group3,starAngle] <;> ring
def starWheelHighRows012345Slice10Deep0Group4 : StarPhaseGroup := ⟨[(4,1)],[(-1,[0,0,0,0,0,0,9]),(-1,[0,0,0,0,0,0,9,14]),(-1,[0,0,0,0,0,0,9,11]),(-1,[0,0,0,0,0,0,9,10]),(-1,[0,0,0,0,0,0,9,10,11]),(-1,[0,0,0,0,0,0,8,8,9]),(-1,[0,0,0,0,0,0,7,7,9]),(-1,[0,0,0,0,0,0,7,7,9,14]),(-1,[0,0,0,0,0,0,7,7,9,11]),(-1,[0,0,0,0,0,0,7,7,9,10]),(-1,[0,0,0,0,0,0,7,7,9,10,11]),(-1,[0,0,0,0,0,0,7,7,8,8,9]),(-1,[0,0,0,0,0,0,4,9]),(-1,[0,0,0,0,0,0,4,9,10]),(-1,[0,0,0,0,0,0,4,7,7,9]),(-1,[0,0,0,0,0,0,4,7,7,9,10]),(-1,[0,0,0,0,0,0,3,9]),(-1,[0,0,0,0,0,0,3,9,11]),(-1,[0,0,0,0,0,0,3,7,7,9]),(-1,[0,0,0,0,0,0,3,7,7,9,11])]⟩
lemma starWheelHighRows012345Slice10Deep0Group4_coeff (v : Fin 16→ℝ) : starGroupRealCoeff (Function.update v 0 1) starWheelHighRows012345Slice10Deep0Group4=((-1)*(v 9)*(1+((v 7))^2)*(1+(v 10)+(v 11)+(v 14)+(v 3)+(v 4)+((v 8))^2+((v 10)*(v 11))+((v 10)*(v 4))+((v 11)*(v 3)))) := by
  simp [starWheelHighRows012345Slice10Deep0Group4,starGroupRealCoeff,starProd,Function.update] <;> ring
lemma starWheelHighRows012345Slice10Deep0Group4_angle (θ : Fin 6→ℝ) : starAngle θ starWheelHighRows012345Slice10Deep0Group4.angle=(θ 4) := by
  simp [starWheelHighRows012345Slice10Deep0Group4,starAngle] <;> ring
def starWheelHighRows012345Slice10Deep0Group5 : StarPhaseGroup := ⟨[(0,1),(4,-1)],[(1,[0,0,0,0,0,0,7,9]),(1,[0,0,0,0,0,0,7,9,14]),(1,[0,0,0,0,0,0,7,9,11]),(1,[0,0,0,0,0,0,7,9,10]),(1,[0,0,0,0,0,0,7,9,10,11]),(1,[0,0,0,0,0,0,7,8,8,9]),(1,[0,0,0,0,0,0,4,7,9]),(1,[0,0,0,0,0,0,4,7,9,10]),(1,[0,0,0,0,0,0,3,7,9]),(1,[0,0,0,0,0,0,3,7,9,11])]⟩
lemma starWheelHighRows012345Slice10Deep0Group5_coeff (v : Fin 16→ℝ) : starGroupRealCoeff (Function.update v 0 1) starWheelHighRows012345Slice10Deep0Group5=((v 7)*(v 9)*(1+(v 10)+(v 11)+(v 14)+(v 3)+(v 4)+((v 8))^2+((v 10)*(v 11))+((v 10)*(v 4))+((v 11)*(v 3)))) := by
  simp [starWheelHighRows012345Slice10Deep0Group5,starGroupRealCoeff,starProd,Function.update] <;> ring
lemma starWheelHighRows012345Slice10Deep0Group5_angle (θ : Fin 6→ℝ) : starAngle θ starWheelHighRows012345Slice10Deep0Group5.angle=(θ 0)+(-(θ 4)) := by
  simp [starWheelHighRows012345Slice10Deep0Group5,starAngle] <;> ring
def starWheelHighRows012345Slice10Deep0Group6 : StarPhaseGroup := ⟨[(0,1)],[(1,[0,0,0,0,0,0,7,15]),(1,[0,0,0,0,0,0,7,14,15]),(1,[0,0,0,0,0,0,7,12]),(1,[0,0,0,0,0,0,7,12,14]),(1,[0,0,0,0,0,0,7,11]),(1,[0,0,0,0,0,0,7,11,15]),(1,[0,0,0,0,0,0,7,11,14]),(2,[0,0,0,0,0,0,7,11,12]),(1,[0,0,0,0,0,0,7,11,12,14]),(1,[0,0,0,0,0,0,7,10,15]),(1,[0,0,0,0,0,0,7,10,12]),(1,[0,0,0,0,0,0,7,10,11]),(1,[0,0,0,0,0,0,7,10,11,15]),(2,[0,0,0,0,0,0,7,10,11,12]),(1,[0,0,0,0,0,0,7,8,8,15]),(1,[0,0,0,0,0,0,7,8,8,12]),(1,[0,0,0,0,0,0,7,8,8,11]),(1,[0,0,0,0,0,0,7,8,8,11,12]),(1,[0,0,0,0,0,0,6,7]),(1,[0,0,0,0,0,0,6,7,14]),(2,[0,0,0,0,0,0,6,7,11]),(1,[0,0,0,0,0,0,6,7,11,14]),(1,[0,0,0,0,0,0,6,7,10]),(2,[0,0,0,0,0,0,6,7,10,11]),(1,[0,0,0,0,0,0,6,7,8,8]),(1,[0,0,0,0,0,0,6,7,8,8,11]),(1,[0,0,0,0,0,0,5,7]),(1,[0,0,0,0,0,0,5,7,14]),(1,[0,0,0,0,0,0,5,7,12]),(1,[0,0,0,0,0,0,5,7,12,14]),(1,[0,0,0,0,0,0,5,7,11]),(1,[0,0,0,0,0,0,5,7,11,12]),(1,[0,0,0,0,0,0,5,7,10]),(1,[0,0,0,0,0,0,5,7,10,12]),(1,[0,0,0,0,0,0,5,7,10,11]),(1,[0,0,0,0,0,0,5,7,10,11,12]),(1,[0,0,0,0,0,0,5,7,8,8]),(1,[0,0,0,0,0,0,5,7,8,8,12]),(1,[0,0,0,0,0,0,4,7,15]),(1,[0,0,0,0,0,0,4,7,12]),(1,[0,0,0,0,0,0,4,7,11]),(1,[0,0,0,0,0,0,4,7,11,12]),(1,[0,0,0,0,0,0,4,7,10,15]),(1,[0,0,0,0,0,0,4,7,10,12]),(1,[0,0,0,0,0,0,4,7,10,11]),(1,[0,0,0,0,0,0,4,7,10,11,12]),(1,[0,0,0,0,0,0,4,6,7]),(1,[0,0,0,0,0,0,4,6,7,11]),(1,[0,0,0,0,0,0,4,6,7,10]),(1,[0,0,0,0,0,0,4,6,7,10,11]),(1,[0,0,0,0,0,0,4,5,7]),(1,[0,0,0,0,0,0,4,5,7,12]),(1,[0,0,0,0,0,0,4,5,7,10]),(1,[0,0,0,0,0,0,4,5,7,10,12]),(1,[0,0,0,0,0,0,3,7,15]),(1,[0,0,0,0,0,0,3,7,12]),(1,[0,0,0,0,0,0,3,7,11]),(1,[0,0,0,0,0,0,3,7,11,15]),(2,[0,0,0,0,0,0,3,7,11,12]),(1,[0,0,0,0,0,0,3,6,7]),(2,[0,0,0,0,0,0,3,6,7,11]),(1,[0,0,0,0,0,0,3,5,7]),(1,[0,0,0,0,0,0,3,5,7,12]),(1,[0,0,0,0,0,0,3,5,7,11]),(1,[0,0,0,0,0,0,3,5,7,11,12])]⟩
lemma starWheelHighRows012345Slice10Deep0Group6_coeff (v : Fin 16→ℝ) : starGroupRealCoeff (Function.update v 0 1) starWheelHighRows012345Slice10Deep0Group6=((v 7)*((v 11)+(v 12)+(v 15)+(v 5)+(v 6)+((v 10)*(v 11))+((v 10)*(v 12))+((v 10)*(v 15))+((v 10)*(v 5))+((v 10)*(v 6))+((v 11)*(v 14))+((v 11)*(v 15))+((v 11)*(v 3))+((v 11)*(v 4))+((v 11)*(v 5))+((v 11)*((v 8))^2)+((v 12)*(v 14))+((v 12)*(v 3))+((v 12)*(v 4))+((v 12)*(v 5))+((v 12)*((v 8))^2)+((v 14)*(v 15))+((v 14)*(v 5))+((v 14)*(v 6))+((v 15)*(v 3))+((v 15)*(v 4))+((v 15)*((v 8))^2)+((v 3)*(v 5))+((v 3)*(v 6))+((v 4)*(v 5))+((v 4)*(v 6))+((v 5)*((v 8))^2)+((v 6)*((v 8))^2)+(2*(v 11)*(v 12))+(2*(v 11)*(v 6))+((v 10)*(v 11)*(v 15))+((v 10)*(v 11)*(v 4))+((v 10)*(v 11)*(v 5))+((v 10)*(v 12)*(v 4))+((v 10)*(v 12)*(v 5))+((v 10)*(v 15)*(v 4))+((v 10)*(v 4)*(v 5))+((v 10)*(v 4)*(v 6))+((v 11)*(v 12)*(v 14))+((v 11)*(v 12)*(v 4))+((v 11)*(v 12)*(v 5))+((v 11)*(v 12)*((v 8))^2)+((v 11)*(v 14)*(v 6))+((v 11)*(v 15)*(v 3))+((v 11)*(v 3)*(v 5))+((v 11)*(v 4)*(v 6))+((v 11)*(v 6)*((v 8))^2)+((v 12)*(v 14)*(v 5))+((v 12)*(v 3)*(v 5))+((v 12)*(v 4)*(v 5))+((v 12)*(v 5)*((v 8))^2)+(2*(v 10)*(v 11)*(v 12))+(2*(v 10)*(v 11)*(v 6))+(2*(v 11)*(v 12)*(v 3))+(2*(v 11)*(v 3)*(v 6))+((v 10)*(v 11)*(v 12)*(v 4))+((v 10)*(v 11)*(v 12)*(v 5))+((v 10)*(v 11)*(v 4)*(v 6))+((v 10)*(v 12)*(v 4)*(v 5))+((v 11)*(v 12)*(v 3)*(v 5)))) := by
  simp [starWheelHighRows012345Slice10Deep0Group6,starGroupRealCoeff,starProd,Function.update] <;> ring
lemma starWheelHighRows012345Slice10Deep0Group6_angle (θ : Fin 6→ℝ) : starAngle θ starWheelHighRows012345Slice10Deep0Group6.angle=(θ 0) := by
  simp [starWheelHighRows012345Slice10Deep0Group6,starAngle] <;> ring
def starWheelHighRows012345Slice10Deep0Group7 : StarPhaseGroup := ⟨[(0,1),(4,1)],[(1,[0,0,0,0,0,0,7,9]),(1,[0,0,0,0,0,0,7,9,14]),(1,[0,0,0,0,0,0,7,9,11]),(1,[0,0,0,0,0,0,7,9,10]),(1,[0,0,0,0,0,0,7,9,10,11]),(1,[0,0,0,0,0,0,7,8,8,9]),(1,[0,0,0,0,0,0,4,7,9]),(1,[0,0,0,0,0,0,4,7,9,10]),(1,[0,0,0,0,0,0,3,7,9]),(1,[0,0,0,0,0,0,3,7,9,11])]⟩
lemma starWheelHighRows012345Slice10Deep0Group7_coeff (v : Fin 16→ℝ) : starGroupRealCoeff (Function.update v 0 1) starWheelHighRows012345Slice10Deep0Group7=((v 7)*(v 9)*(1+(v 10)+(v 11)+(v 14)+(v 3)+(v 4)+((v 8))^2+((v 10)*(v 11))+((v 10)*(v 4))+((v 11)*(v 3)))) := by
  simp [starWheelHighRows012345Slice10Deep0Group7,starGroupRealCoeff,starProd,Function.update] <;> ring
lemma starWheelHighRows012345Slice10Deep0Group7_angle (θ : Fin 6→ℝ) : starAngle θ starWheelHighRows012345Slice10Deep0Group7.angle=(θ 0)+(θ 4) := by
  simp [starWheelHighRows012345Slice10Deep0Group7,starAngle] <;> ring
def starWheelHighRows012345Slice10Deep0GroupList : List StarPhaseGroup := [starWheelHighRows012345Slice10Deep0Group0,starWheelHighRows012345Slice10Deep0Group1,starWheelHighRows012345Slice10Deep0Group2,starWheelHighRows012345Slice10Deep0Group3,starWheelHighRows012345Slice10Deep0Group4,starWheelHighRows012345Slice10Deep0Group5,starWheelHighRows012345Slice10Deep0Group6,starWheelHighRows012345Slice10Deep0Group7]
theorem starWheelHighRows012345Slice10Deep0GroupList_exact : starRawTransparentNormalize (starPhaseGroupsExpand starWheelHighRows012345Slice10Deep0GroupList) = starRawTransparentNormalize starWheelHighRows012345Slice10Deep0 := by decide +kernel
lemma starWheelHighRows012345Slice10Deep0_factored_gap (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starRawGap (Function.update v 0 1) θ starWheelHighRows012345Slice10Deep0 = (((starWheelSignedPhaseTerm (((v 7)*(v 9)*(1+(v 10)+(v 11)+(v 14)+(v 3)+(v 4)+((v 8))^2+((v 10)*(v 11))+((v 10)*(v 4))+((v 11)*(v 3))))) ((-(θ 0))+(-(θ 4)))+starWheelSignedPhaseTerm (((v 7)*((v 11)+(v 12)+(v 15)+(v 5)+(v 6)+((v 10)*(v 11))+((v 10)*(v 12))+((v 10)*(v 15))+((v 10)*(v 5))+((v 10)*(v 6))+((v 11)*(v 14))+((v 11)*(v 15))+((v 11)*(v 3))+((v 11)*(v 4))+((v 11)*(v 5))+((v 11)*((v 8))^2)+((v 12)*(v 14))+((v 12)*(v 3))+((v 12)*(v 4))+((v 12)*(v 5))+((v 12)*((v 8))^2)+((v 14)*(v 15))+((v 14)*(v 5))+((v 14)*(v 6))+((v 15)*(v 3))+((v 15)*(v 4))+((v 15)*((v 8))^2)+((v 3)*(v 5))+((v 3)*(v 6))+((v 4)*(v 5))+((v 4)*(v 6))+((v 5)*((v 8))^2)+((v 6)*((v 8))^2)+(2*(v 11)*(v 12))+(2*(v 11)*(v 6))+((v 10)*(v 11)*(v 15))+((v 10)*(v 11)*(v 4))+((v 10)*(v 11)*(v 5))+((v 10)*(v 12)*(v 4))+((v 10)*(v 12)*(v 5))+((v 10)*(v 15)*(v 4))+((v 10)*(v 4)*(v 5))+((v 10)*(v 4)*(v 6))+((v 11)*(v 12)*(v 14))+((v 11)*(v 12)*(v 4))+((v 11)*(v 12)*(v 5))+((v 11)*(v 12)*((v 8))^2)+((v 11)*(v 14)*(v 6))+((v 11)*(v 15)*(v 3))+((v 11)*(v 3)*(v 5))+((v 11)*(v 4)*(v 6))+((v 11)*(v 6)*((v 8))^2)+((v 12)*(v 14)*(v 5))+((v 12)*(v 3)*(v 5))+((v 12)*(v 4)*(v 5))+((v 12)*(v 5)*((v 8))^2)+(2*(v 10)*(v 11)*(v 12))+(2*(v 10)*(v 11)*(v 6))+(2*(v 11)*(v 12)*(v 3))+(2*(v 11)*(v 3)*(v 6))+((v 10)*(v 11)*(v 12)*(v 4))+((v 10)*(v 11)*(v 12)*(v 5))+((v 10)*(v 11)*(v 4)*(v 6))+((v 10)*(v 12)*(v 4)*(v 5))+((v 11)*(v 12)*(v 3)*(v 5))))) ((-(θ 0))))+(starWheelSignedPhaseTerm (((v 7)*(v 9)*(1+(v 10)+(v 11)+(v 14)+(v 3)+(v 4)+((v 8))^2+((v 10)*(v 11))+((v 10)*(v 4))+((v 11)*(v 3))))) ((-(θ 0))+(θ 4))+starWheelSignedPhaseTerm (((-1)*(v 9)*(1+((v 7))^2)*(1+(v 10)+(v 11)+(v 14)+(v 3)+(v 4)+((v 8))^2+((v 10)*(v 11))+((v 10)*(v 4))+((v 11)*(v 3))))) ((-(θ 4)))))+((starWheelSignedPhaseTerm (((-1)*(v 9)*(1+((v 7))^2)*(1+(v 10)+(v 11)+(v 14)+(v 3)+(v 4)+((v 8))^2+((v 10)*(v 11))+((v 10)*(v 4))+((v 11)*(v 3))))) ((θ 4))+starWheelSignedPhaseTerm (((v 7)*(v 9)*(1+(v 10)+(v 11)+(v 14)+(v 3)+(v 4)+((v 8))^2+((v 10)*(v 11))+((v 10)*(v 4))+((v 11)*(v 3))))) ((θ 0)+(-(θ 4))))+(starWheelSignedPhaseTerm (((v 7)*((v 11)+(v 12)+(v 15)+(v 5)+(v 6)+((v 10)*(v 11))+((v 10)*(v 12))+((v 10)*(v 15))+((v 10)*(v 5))+((v 10)*(v 6))+((v 11)*(v 14))+((v 11)*(v 15))+((v 11)*(v 3))+((v 11)*(v 4))+((v 11)*(v 5))+((v 11)*((v 8))^2)+((v 12)*(v 14))+((v 12)*(v 3))+((v 12)*(v 4))+((v 12)*(v 5))+((v 12)*((v 8))^2)+((v 14)*(v 15))+((v 14)*(v 5))+((v 14)*(v 6))+((v 15)*(v 3))+((v 15)*(v 4))+((v 15)*((v 8))^2)+((v 3)*(v 5))+((v 3)*(v 6))+((v 4)*(v 5))+((v 4)*(v 6))+((v 5)*((v 8))^2)+((v 6)*((v 8))^2)+(2*(v 11)*(v 12))+(2*(v 11)*(v 6))+((v 10)*(v 11)*(v 15))+((v 10)*(v 11)*(v 4))+((v 10)*(v 11)*(v 5))+((v 10)*(v 12)*(v 4))+((v 10)*(v 12)*(v 5))+((v 10)*(v 15)*(v 4))+((v 10)*(v 4)*(v 5))+((v 10)*(v 4)*(v 6))+((v 11)*(v 12)*(v 14))+((v 11)*(v 12)*(v 4))+((v 11)*(v 12)*(v 5))+((v 11)*(v 12)*((v 8))^2)+((v 11)*(v 14)*(v 6))+((v 11)*(v 15)*(v 3))+((v 11)*(v 3)*(v 5))+((v 11)*(v 4)*(v 6))+((v 11)*(v 6)*((v 8))^2)+((v 12)*(v 14)*(v 5))+((v 12)*(v 3)*(v 5))+((v 12)*(v 4)*(v 5))+((v 12)*(v 5)*((v 8))^2)+(2*(v 10)*(v 11)*(v 12))+(2*(v 10)*(v 11)*(v 6))+(2*(v 11)*(v 12)*(v 3))+(2*(v 11)*(v 3)*(v 6))+((v 10)*(v 11)*(v 12)*(v 4))+((v 10)*(v 11)*(v 12)*(v 5))+((v 10)*(v 11)*(v 4)*(v 6))+((v 10)*(v 12)*(v 4)*(v 5))+((v 11)*(v 12)*(v 3)*(v 5))))) ((θ 0))+starWheelSignedPhaseTerm (((v 7)*(v 9)*(1+(v 10)+(v 11)+(v 14)+(v 3)+(v 4)+((v 8))^2+((v 10)*(v 11))+((v 10)*(v 4))+((v 11)*(v 3))))) ((θ 0)+(θ 4))))) := by
  rw [←starWheelTransparentNormalize_gap (Function.update v 0 1) θ starWheelHighRows012345Slice10Deep0,←starWheelHighRows012345Slice10Deep0GroupList_exact,starWheelTransparentNormalize_gap]
  simp only [starWheelHighRows012345Slice10Deep0GroupList,starPhaseGroupsExpand_cons,starRawGap_append,starWheelSignedGroup_gap,starWheelHighRows012345Slice10Deep0Group0_coeff,starWheelHighRows012345Slice10Deep0Group1_coeff,starWheelHighRows012345Slice10Deep0Group2_coeff,starWheelHighRows012345Slice10Deep0Group3_coeff,starWheelHighRows012345Slice10Deep0Group4_coeff,starWheelHighRows012345Slice10Deep0Group5_coeff,starWheelHighRows012345Slice10Deep0Group6_coeff,starWheelHighRows012345Slice10Deep0Group7_coeff,starWheelHighRows012345Slice10Deep0Group0_angle,starWheelHighRows012345Slice10Deep0Group1_angle,starWheelHighRows012345Slice10Deep0Group2_angle,starWheelHighRows012345Slice10Deep0Group3_angle,starWheelHighRows012345Slice10Deep0Group4_angle,starWheelHighRows012345Slice10Deep0Group5_angle,starWheelHighRows012345Slice10Deep0Group6_angle,starWheelHighRows012345Slice10Deep0Group7_angle]
  simp [starPhaseGroupsExpand,starRawGap,starRawSum] <;> ring
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators

theorem starWheelHighGap012345Slice10Deep0 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2) (h2 : v 5*v 6=v 15+(v 9)^2) :
  starWheelSlice6Deep (starWheelHighLocal012345Matrix v 0) 1 0 0-starWheelSlice6Deep (starWheelHighLocal012345Matrix v θ) 1 0 0=starRawGap (Function.update v 0 1) θ starWheelHighRows012345Slice10Deep0 := by
  let Q0 : ℂ := ((-1)*((v 7:ℂ))^2*(1+(v 10:ℂ)+(v 3:ℂ))*(((-1)*(v 11:ℂ))+((-1)*(v 12:ℂ))+((-1)*(v 5:ℂ))+((-1)*(v 6:ℂ))+((-1)*((v 11:ℂ))^2)+((-1)*(v 11:ℂ)*(v 4:ℂ))+((-1)*(v 11:ℂ)*(v 5:ℂ))+((-1)*(v 12:ℂ)*(v 4:ℂ))+((-1)*(v 12:ℂ)*(v 5:ℂ))+((-1)*(v 12:ℂ)*((v 11:ℂ))^2)+((-1)*(v 4:ℂ)*(v 5:ℂ))+((-1)*(v 4:ℂ)*(v 6:ℂ))+((-1)*(v 5:ℂ)*(v 6:ℂ))+((-1)*(v 6:ℂ)*((v 11:ℂ))^2)+((-1)*(v 9:ℂ)*phase (-(θ 4)))+((-1)*(v 9:ℂ)*phase (θ 4))+((-2)*(v 11:ℂ)*(v 12:ℂ))+((-2)*(v 11:ℂ)*(v 6:ℂ))+(phase (-(θ 3))*phase (θ 3)*((v 11:ℂ))^2)+(phase (-(θ 4))*phase (θ 4)*((v 9:ℂ))^2)+((-1)*(v 11:ℂ)*(v 12:ℂ)*(v 4:ℂ))+((-1)*(v 11:ℂ)*(v 12:ℂ)*(v 5:ℂ))+((-1)*(v 11:ℂ)*(v 4:ℂ)*(v 6:ℂ))+((-1)*(v 11:ℂ)*(v 5:ℂ)*(v 6:ℂ))+((-1)*(v 11:ℂ)*(v 9:ℂ)*phase (-(θ 4)))+((-1)*(v 11:ℂ)*(v 9:ℂ)*phase (θ 4))+((-1)*(v 12:ℂ)*(v 4:ℂ)*(v 5:ℂ))+((-1)*(v 4:ℂ)*(v 5:ℂ)*(v 6:ℂ))+((-1)*(v 4:ℂ)*(v 9:ℂ)*phase (-(θ 4)))+((-1)*(v 4:ℂ)*(v 9:ℂ)*phase (θ 4))+((v 11:ℂ)*phase (-(θ 4))*phase (θ 4)*((v 9:ℂ))^2)+((v 12:ℂ)*phase (-(θ 3))*phase (θ 3)*((v 11:ℂ))^2)+((v 4:ℂ)*phase (-(θ 4))*phase (θ 4)*((v 9:ℂ))^2)+((v 6:ℂ)*phase (-(θ 3))*phase (θ 3)*((v 11:ℂ))^2)))
  let Q3 : ℂ := (((v 11:ℂ))^2*(1+(v 10:ℂ)+(v 3:ℂ))*(1+(v 12:ℂ)+(v 6:ℂ))*((-1)+((-1)*((v 7:ℂ))^2)+((v 7:ℂ)*phase (-(θ 0)))+((v 7:ℂ)*phase (θ 0))))
  let Q4 : ℂ := (((v 9:ℂ))^2*(1+(v 10:ℂ)+(v 3:ℂ))*(1+(v 11:ℂ)+(v 4:ℂ))*((-1)+((-1)*((v 7:ℂ))^2)+((v 7:ℂ)*phase (-(θ 0)))+((v 7:ℂ)*phase (θ 0))))
  let Q7 : ℂ := (((-2)*(v 9:ℂ))+((v 9:ℂ)*phase (-(θ 4)))+((v 9:ℂ)*phase (θ 4))+((-2)*(v 7:ℂ)*((v 9:ℂ))^2)+((-2)*(v 9:ℂ)*((v 7:ℂ))^2)+(2*(v 11:ℂ)*(v 7:ℂ))+(2*(v 12:ℂ)*(v 7:ℂ))+(2*(v 5:ℂ)*(v 7:ℂ))+(2*(v 6:ℂ)*(v 7:ℂ))+(4*(v 7:ℂ)*(v 9:ℂ))+((v 7:ℂ)*phase (-(θ 0))*((v 9:ℂ))^2)+((v 7:ℂ)*phase (θ 0)*((v 9:ℂ))^2)+((v 9:ℂ)*phase (-(θ 4))*((v 7:ℂ))^2)+((v 9:ℂ)*phase (θ 4)*((v 7:ℂ))^2)+((-1)*(v 11:ℂ)*(v 7:ℂ)*phase (-(θ 0)))+((-1)*(v 11:ℂ)*(v 7:ℂ)*phase (θ 0))+((-1)*(v 12:ℂ)*(v 7:ℂ)*phase (-(θ 0)))+((-1)*(v 12:ℂ)*(v 7:ℂ)*phase (θ 0))+((-1)*(v 5:ℂ)*(v 7:ℂ)*phase (-(θ 0)))+((-1)*(v 5:ℂ)*(v 7:ℂ)*phase (θ 0))+((-1)*(v 6:ℂ)*(v 7:ℂ)*phase (-(θ 0)))+((-1)*(v 6:ℂ)*(v 7:ℂ)*phase (θ 0))+(2*(v 11:ℂ)*(v 12:ℂ)*(v 7:ℂ))+(2*(v 11:ℂ)*(v 6:ℂ)*(v 7:ℂ))+(2*(v 12:ℂ)*(v 5:ℂ)*(v 7:ℂ))+(2*(v 5:ℂ)*(v 6:ℂ)*(v 7:ℂ))+((-1)*(v 11:ℂ)*(v 12:ℂ)*(v 7:ℂ)*phase (-(θ 0)))+((-1)*(v 11:ℂ)*(v 12:ℂ)*(v 7:ℂ)*phase (θ 0))+((-1)*(v 11:ℂ)*(v 6:ℂ)*(v 7:ℂ)*phase (-(θ 0)))+((-1)*(v 11:ℂ)*(v 6:ℂ)*(v 7:ℂ)*phase (θ 0))+((-1)*(v 12:ℂ)*(v 5:ℂ)*(v 7:ℂ)*phase (-(θ 0)))+((-1)*(v 12:ℂ)*(v 5:ℂ)*(v 7:ℂ)*phase (θ 0))+((-1)*(v 5:ℂ)*(v 6:ℂ)*(v 7:ℂ)*phase (-(θ 0)))+((-1)*(v 5:ℂ)*(v 6:ℂ)*(v 7:ℂ)*phase (θ 0))+((-1)*(v 7:ℂ)*(v 9:ℂ)*phase (-(θ 0))*phase (-(θ 4)))+((-1)*(v 7:ℂ)*(v 9:ℂ)*phase (-(θ 0))*phase (θ 4))+((-1)*(v 7:ℂ)*(v 9:ℂ)*phase (-(θ 4))*phase (θ 0))+((-1)*(v 7:ℂ)*(v 9:ℂ)*phase (θ 0)*phase (θ 4)))
  let Q8 : ℂ := ((-1)*(v 7:ℂ)*((-2)+phase (-(θ 0))+phase (θ 0))*(1+(v 10:ℂ)+(v 11:ℂ)+(v 14:ℂ)+(v 3:ℂ)+(v 4:ℂ)+((v 8:ℂ))^2+((v 10:ℂ)*(v 11:ℂ))+((v 10:ℂ)*(v 4:ℂ))+((v 11:ℂ)*(v 3:ℂ))))
  have G : starWheelSlice6Deep (starWheelHighLocal012345Matrix v 0) 1 0 0-starWheelSlice6Deep (starWheelHighLocal012345Matrix v θ) 1 0 0 = starRawGap (Function.update v 0 1) θ starWheelHighRows012345Slice10Deep0+Q0*(phase (θ 0)*phase (-(θ 0))-1)+Q3*(phase (θ 3)*phase (-(θ 3))-1)+Q4*(phase (θ 4)*phase (-(θ 4))-1)+Q7*((v 3:ℂ)*(v 4:ℂ)-(v 14:ℂ)-(v 8:ℂ)^2)+Q8*((v 5:ℂ)*(v 6:ℂ)-(v 15:ℂ)-(v 9:ℂ)^2) := by
    rw [starWheelHighRows012345Slice10Deep0_factored_gap]
    change ((-1:ℂ)^1)*(1-(v 7:ℂ)*phase ((0 : Fin 6→ℝ) 0))*(((-1:ℂ)^0)*(1-(v 7:ℂ)*phase (-((0 : Fin 6→ℝ) 0)))*(((-1:ℂ)^0)*(1+(v 3:ℂ)+(v 10:ℂ))*(((1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(1+(v 6:ℂ)+(v 12:ℂ))-(1+(v 4:ℂ)+(v 11:ℂ))*(1-(v 9:ℂ)*phase ((0 : Fin 6→ℝ) 4))*(1-(v 9:ℂ)*phase (-((0 : Fin 6→ℝ) 4)))-((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1+(v 6:ℂ)+(v 12:ℂ))+((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(1-(v 9:ℂ)*phase ((0 : Fin 6→ℝ) 4))*(0)+(0)*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1-(v 9:ℂ)*phase (-((0 : Fin 6→ℝ) 4)))-(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(0)))))-(((-1:ℂ)^1)*(1-(v 7:ℂ)*phase (θ 0))*(((-1:ℂ)^0)*(1-(v 7:ℂ)*phase (-(θ 0)))*(((-1:ℂ)^0)*(1+(v 3:ℂ)+(v 10:ℂ))*(((1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(1+(v 6:ℂ)+(v 12:ℂ))-(1+(v 4:ℂ)+(v 11:ℂ))*(1-(v 9:ℂ)*phase (θ 4))*(1-(v 9:ℂ)*phase (-(θ 4)))-((v 11:ℂ)*phase (θ 3))*((v 11:ℂ)*phase (-(θ 3)))*(1+(v 6:ℂ)+(v 12:ℂ))+((v 11:ℂ)*phase (θ 3))*(1-(v 9:ℂ)*phase (θ 4))*(0)+(0)*((v 11:ℂ)*phase (-(θ 3)))*(1-(v 9:ℂ)*phase (-(θ 4)))-(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(0))))))=_
    simp [starWheelSignedPhaseTerm,Q0,Q3,Q4,Q7,Q8,phase_add,phase_zero,neg_add,neg_neg,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow] <;> push_cast <;> ring
  have R0 : phase (θ 0)*phase (-(θ 0))-1=0 := by rw [phase_unit,sub_self]
  have R3 : phase (θ 3)*phase (-(θ 3))-1=0 := by rw [phase_unit,sub_self]
  have R4 : phase (θ 4)*phase (-(θ 4))-1=0 := by rw [phase_unit,sub_self]
  have Hc7 : (v 3:ℂ)*(v 4:ℂ)=(v 14:ℂ)+(v 8:ℂ)^2 := by exact_mod_cast h1
  have R7 : (v 3:ℂ)*(v 4:ℂ)-(v 14:ℂ)-(v 8:ℂ)^2=0 := by linear_combination Hc7
  have Hc8 : (v 5:ℂ)*(v 6:ℂ)=(v 15:ℂ)+(v 9:ℂ)^2 := by exact_mod_cast h2
  have R8 : (v 5:ℂ)*(v 6:ℂ)-(v 15:ℂ)-(v 9:ℂ)^2=0 := by linear_combination Hc8
  simpa only [R0,R3,R4,R7,R8,mul_zero,add_zero,zero_add] using G
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
def starWheelHighRows012345Slice10Deep1 : List StarRawTerm := [⟨1,⟨[0,0,0,0,0,0,9],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,9],[(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,15],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,15],[(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,12],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,12],[(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,11],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,11],[(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,11,12],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,11,12],[(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,9],[(2,-1),(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,9],[(2,-1),(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,9],[(2,1),(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,9],[(2,1),(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,8,9],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,8,9],[(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,15],[(0,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,15],[(0,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,12],[(0,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,12],[(0,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,11],[(0,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,11],[(0,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,11,12],[(0,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,11,12],[(0,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,9],[(0,-1),(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,9],[(0,-1),(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,9],[(0,1),(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,9],[(0,1),(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,15],[(0,-1),(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,15],[(0,-1),(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,15],[(0,1),(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,15],[(0,1),(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,12],[(0,-1),(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,12],[(0,-1),(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,12],[(0,1),(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,12],[(0,1),(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,11],[(0,-1),(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,11],[(0,-1),(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,11],[(0,1),(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,11],[(0,1),(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,11,12],[(0,-1),(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,11,12],[(0,-1),(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,11,12],[(0,1),(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,11,12],[(0,1),(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,9],[(0,-1),(2,-1),(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,9],[(0,-1),(2,-1),(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,9],[(0,-1),(2,1),(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,9],[(0,-1),(2,1),(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,9],[(0,1),(2,-1),(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,9],[(0,1),(2,-1),(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,9],[(0,1),(2,1),(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,9],[(0,1),(2,1),(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,8,8,15],[(0,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,8,8,15],[(0,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,8,8,12],[(0,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,8,8,12],[(0,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,8,8,11],[(0,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,8,8,11],[(0,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,8,8,11,12],[(0,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,8,8,11,12],[(0,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,8,8,9],[(0,-1),(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,8,8,9],[(0,-1),(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,8,8,9],[(0,1),(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,8,8,9],[(0,1),(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,7,9],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,7,9],[(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,7,8,15],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,7,8,15],[(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,7,8,12],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,7,8,12],[(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,7,8,11],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,7,8,11],[(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,7,8,11,12],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,7,8,11,12],[(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,7,8,9],[(2,-1),(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,7,8,9],[(2,-1),(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,7,8,9],[(2,1),(4,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,7,8,9],[(2,1),(4,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,7,8,8,9],[(4,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,7,8,8,9],[(4,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,6,8],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,6,8],[(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,6,8,11],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,6,8,11],[(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,6,7],[(0,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,6,7],[(0,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,6,7,11],[(0,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,6,7,11],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,6,7,8],[(0,-1),(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,6,7,8],[(0,-1),(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,6,7,8],[(0,1),(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,6,7,8],[(0,1),(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,6,7,8,11],[(0,-1),(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,6,7,8,11],[(0,-1),(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,6,7,8,11],[(0,1),(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,6,7,8,11],[(0,1),(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,6,7,8,8],[(0,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,6,7,8,8],[(0,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,6,7,8,8,11],[(0,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,6,7,8,8,11],[(0,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,6,7,7,8],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,6,7,7,8],[(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,6,7,7,8,11],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,6,7,7,8,11],[(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,5,8],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,5,8],[(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,5,8,12],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,5,8,12],[(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,5,7],[(0,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,5,7],[(0,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,5,7,12],[(0,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,5,7,12],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,7,8],[(0,-1),(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,7,8],[(0,-1),(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,7,8],[(0,1),(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,7,8],[(0,1),(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,7,8,12],[(0,-1),(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,7,8,12],[(0,-1),(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,7,8,12],[(0,1),(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,7,8,12],[(0,1),(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,5,7,8,8],[(0,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,5,7,8,8],[(0,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,5,7,8,8,12],[(0,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,5,7,8,8,12],[(0,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,5,7,7,8],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,5,7,7,8],[(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,5,7,7,8,12],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,5,7,7,8,12],[(2,1) ]⟩⟩]
theorem starWheelHighGap012345Slice10Deep1 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2) (h2 : v 5*v 6=v 15+(v 9)^2) :
  starWheelSlice6Deep (starWheelHighLocal012345Matrix v 0) 1 0 1-starWheelSlice6Deep (starWheelHighLocal012345Matrix v θ) 1 0 1=starRawGap (Function.update v 0 1) θ starWheelHighRows012345Slice10Deep1 := by
  let Q0 : ℂ := (((v 7:ℂ))^2*((-1)+((v 8:ℂ)*phase (-(θ 2))))*((-1)+((v 8:ℂ)*phase (θ 2)))*(((-1)*(v 11:ℂ))+((-1)*(v 12:ℂ))+((-1)*(v 5:ℂ))+((-1)*(v 6:ℂ))+((-1)*(v 11:ℂ)*(v 12:ℂ))+((-1)*(v 11:ℂ)*(v 6:ℂ))+((-1)*(v 12:ℂ)*(v 5:ℂ))+((-1)*(v 5:ℂ)*(v 6:ℂ))+((-1)*(v 9:ℂ)*phase (-(θ 4)))+((-1)*(v 9:ℂ)*phase (θ 4))+(phase (-(θ 4))*phase (θ 4)*((v 9:ℂ))^2)))
  let Q2 : ℂ := ((-1)*((v 8:ℂ))^2*((-1)+((-1)*((v 7:ℂ))^2)+((v 7:ℂ)*phase (-(θ 0)))+((v 7:ℂ)*phase (θ 0)))*(((-1)*(v 11:ℂ))+((-1)*(v 12:ℂ))+((-1)*(v 5:ℂ))+((-1)*(v 6:ℂ))+((-1)*(v 11:ℂ)*(v 12:ℂ))+((-1)*(v 11:ℂ)*(v 6:ℂ))+((-1)*(v 12:ℂ)*(v 5:ℂ))+((-1)*(v 5:ℂ)*(v 6:ℂ))+((-1)*(v 9:ℂ)*phase (-(θ 4)))+((-1)*(v 9:ℂ)*phase (θ 4))+(phase (-(θ 4))*phase (θ 4)*((v 9:ℂ))^2)))
  let Q4 : ℂ := (((v 9:ℂ))^2*((-1)+((-1)*((v 7:ℂ))^2)+((v 7:ℂ)*phase (-(θ 0)))+((v 7:ℂ)*phase (θ 0)))*((-1)+((-1)*((v 8:ℂ))^2)+((v 8:ℂ)*phase (-(θ 2)))+((v 8:ℂ)*phase (θ 2))))
  let Q8 : ℂ := (((-2)*(v 7:ℂ))+((-2)*(v 8:ℂ))+((v 7:ℂ)*phase (-(θ 0)))+((v 7:ℂ)*phase (θ 0))+((v 8:ℂ)*phase (-(θ 2)))+((v 8:ℂ)*phase (θ 2))+((-2)*(v 7:ℂ)*((v 8:ℂ))^2)+((-2)*(v 8:ℂ)*((v 7:ℂ))^2)+(4*(v 7:ℂ)*(v 8:ℂ))+((v 7:ℂ)*phase (-(θ 0))*((v 8:ℂ))^2)+((v 7:ℂ)*phase (θ 0)*((v 8:ℂ))^2)+((v 8:ℂ)*phase (-(θ 2))*((v 7:ℂ))^2)+((v 8:ℂ)*phase (θ 2)*((v 7:ℂ))^2)+((-1)*(v 7:ℂ)*(v 8:ℂ)*phase (-(θ 0))*phase (-(θ 2)))+((-1)*(v 7:ℂ)*(v 8:ℂ)*phase (-(θ 0))*phase (θ 2))+((-1)*(v 7:ℂ)*(v 8:ℂ)*phase (-(θ 2))*phase (θ 0))+((-1)*(v 7:ℂ)*(v 8:ℂ)*phase (θ 0)*phase (θ 2)))
  have G : starWheelSlice6Deep (starWheelHighLocal012345Matrix v 0) 1 0 1-starWheelSlice6Deep (starWheelHighLocal012345Matrix v θ) 1 0 1 = starRawGap (Function.update v 0 1) θ starWheelHighRows012345Slice10Deep1+Q0*(phase (θ 0)*phase (-(θ 0))-1)+Q2*(phase (θ 2)*phase (-(θ 2))-1)+Q4*(phase (θ 4)*phase (-(θ 4))-1)+Q8*((v 5:ℂ)*(v 6:ℂ)-(v 15:ℂ)-(v 9:ℂ)^2) := by
    change ((-1:ℂ)^1)*(1-(v 7:ℂ)*phase ((0 : Fin 6→ℝ) 0))*(((-1:ℂ)^0)*(1-(v 7:ℂ)*phase (-((0 : Fin 6→ℝ) 0)))*(((-1:ℂ)^1)*(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(((1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*(1+(v 5:ℂ)+(v 11:ℂ))*(1+(v 6:ℂ)+(v 12:ℂ))-(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*(1-(v 9:ℂ)*phase ((0 : Fin 6→ℝ) 4))*(1-(v 9:ℂ)*phase (-((0 : Fin 6→ℝ) 4)))-((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*(1+(v 6:ℂ)+(v 12:ℂ))+((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(1-(v 9:ℂ)*phase ((0 : Fin 6→ℝ) 4))*(0)+(0)*(0)*(1-(v 9:ℂ)*phase (-((0 : Fin 6→ℝ) 4)))-(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(0)))))-(((-1:ℂ)^1)*(1-(v 7:ℂ)*phase (θ 0))*(((-1:ℂ)^0)*(1-(v 7:ℂ)*phase (-(θ 0)))*(((-1:ℂ)^1)*(1-(v 8:ℂ)*phase (θ 2))*(((1-(v 8:ℂ)*phase (-(θ 2)))*(1+(v 5:ℂ)+(v 11:ℂ))*(1+(v 6:ℂ)+(v 12:ℂ))-(1-(v 8:ℂ)*phase (-(θ 2)))*(1-(v 9:ℂ)*phase (θ 4))*(1-(v 9:ℂ)*phase (-(θ 4)))-((v 11:ℂ)*phase (θ 3))*(0)*(1+(v 6:ℂ)+(v 12:ℂ))+((v 11:ℂ)*phase (θ 3))*(1-(v 9:ℂ)*phase (θ 4))*(0)+(0)*(0)*(1-(v 9:ℂ)*phase (-(θ 4)))-(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(0))))))=_
    simp [starWheelHighRows012345Slice10Deep1,Q0,Q2,Q4,Q8,starRawGap,starRawSum,starRawEval,starProd,starAngle,Function.update,phase_add,phase_zero,neg_add,neg_neg,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow] <;> push_cast <;> ring
  have R0 : phase (θ 0)*phase (-(θ 0))-1=0 := by rw [phase_unit,sub_self]
  have R2 : phase (θ 2)*phase (-(θ 2))-1=0 := by rw [phase_unit,sub_self]
  have R4 : phase (θ 4)*phase (-(θ 4))-1=0 := by rw [phase_unit,sub_self]
  have Hc8 : (v 5:ℂ)*(v 6:ℂ)=(v 15:ℂ)+(v 9:ℂ)^2 := by exact_mod_cast h2
  have R8 : (v 5:ℂ)*(v 6:ℂ)-(v 15:ℂ)-(v 9:ℂ)^2=0 := by linear_combination Hc8
  simpa only [R0,R2,R4,R8,mul_zero,add_zero,zero_add] using G
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
def starWheelHighRows012345Slice10Deep2 : List StarRawTerm := []
theorem starWheelHighGap012345Slice10Deep2 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2) (h2 : v 5*v 6=v 15+(v 9)^2) :
  starWheelSlice6Deep (starWheelHighLocal012345Matrix v 0) 1 0 2-starWheelSlice6Deep (starWheelHighLocal012345Matrix v θ) 1 0 2=starRawGap (Function.update v 0 1) θ starWheelHighRows012345Slice10Deep2 := by
  have G : starWheelSlice6Deep (starWheelHighLocal012345Matrix v 0) 1 0 2-starWheelSlice6Deep (starWheelHighLocal012345Matrix v θ) 1 0 2 = starRawGap (Function.update v 0 1) θ starWheelHighRows012345Slice10Deep2 := by
    change ((-1:ℂ)^1)*(1-(v 7:ℂ)*phase ((0 : Fin 6→ℝ) 0))*(((-1:ℂ)^0)*(1-(v 7:ℂ)*phase (-((0 : Fin 6→ℝ) 0)))*(((-1:ℂ)^2)*(0)*(((1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1+(v 6:ℂ)+(v 12:ℂ))-(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*(1-(v 9:ℂ)*phase ((0 : Fin 6→ℝ) 4))*(0)-(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1+(v 6:ℂ)+(v 12:ℂ))+(1+(v 4:ℂ)+(v 11:ℂ))*(1-(v 9:ℂ)*phase ((0 : Fin 6→ℝ) 4))*(0)+(0)*(0)*(0)-(0)*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(0)))))-(((-1:ℂ)^1)*(1-(v 7:ℂ)*phase (θ 0))*(((-1:ℂ)^0)*(1-(v 7:ℂ)*phase (-(θ 0)))*(((-1:ℂ)^2)*(0)*(((1-(v 8:ℂ)*phase (-(θ 2)))*((v 11:ℂ)*phase (-(θ 3)))*(1+(v 6:ℂ)+(v 12:ℂ))-(1-(v 8:ℂ)*phase (-(θ 2)))*(1-(v 9:ℂ)*phase (θ 4))*(0)-(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1+(v 6:ℂ)+(v 12:ℂ))+(1+(v 4:ℂ)+(v 11:ℂ))*(1-(v 9:ℂ)*phase (θ 4))*(0)+(0)*(0)*(0)-(0)*((v 11:ℂ)*phase (-(θ 3)))*(0))))))=_
    simp [starWheelHighRows012345Slice10Deep2,starRawGap,starRawSum,starRawEval,starProd,starAngle,Function.update,phase_add,phase_zero,neg_add,neg_neg,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow] <;> push_cast <;> ring
  exact G
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
def starWheelHighRows012345Slice10Deep3 : List StarRawTerm := []
theorem starWheelHighGap012345Slice10Deep3 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2) (h2 : v 5*v 6=v 15+(v 9)^2) :
  starWheelSlice6Deep (starWheelHighLocal012345Matrix v 0) 1 0 3-starWheelSlice6Deep (starWheelHighLocal012345Matrix v θ) 1 0 3=starRawGap (Function.update v 0 1) θ starWheelHighRows012345Slice10Deep3 := by
  have G : starWheelSlice6Deep (starWheelHighLocal012345Matrix v 0) 1 0 3-starWheelSlice6Deep (starWheelHighLocal012345Matrix v θ) 1 0 3 = starRawGap (Function.update v 0 1) θ starWheelHighRows012345Slice10Deep3 := by
    change ((-1:ℂ)^1)*(1-(v 7:ℂ)*phase ((0 : Fin 6→ℝ) 0))*(((-1:ℂ)^0)*(1-(v 7:ℂ)*phase (-((0 : Fin 6→ℝ) 0)))*(((-1:ℂ)^3)*(0)*(((1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1-(v 9:ℂ)*phase (-((0 : Fin 6→ℝ) 4)))-(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*(1+(v 5:ℂ)+(v 11:ℂ))*(0)-(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1-(v 9:ℂ)*phase (-((0 : Fin 6→ℝ) 4)))+(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(0)+((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*(0)-((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(0)))))-(((-1:ℂ)^1)*(1-(v 7:ℂ)*phase (θ 0))*(((-1:ℂ)^0)*(1-(v 7:ℂ)*phase (-(θ 0)))*(((-1:ℂ)^3)*(0)*(((1-(v 8:ℂ)*phase (-(θ 2)))*((v 11:ℂ)*phase (-(θ 3)))*(1-(v 9:ℂ)*phase (-(θ 4)))-(1-(v 8:ℂ)*phase (-(θ 2)))*(1+(v 5:ℂ)+(v 11:ℂ))*(0)-(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1-(v 9:ℂ)*phase (-(θ 4)))+(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(0)+((v 11:ℂ)*phase (θ 3))*(0)*(0)-((v 11:ℂ)*phase (θ 3))*((v 11:ℂ)*phase (-(θ 3)))*(0))))))=_
    simp [starWheelHighRows012345Slice10Deep3,starRawGap,starRawSum,starRawEval,starProd,starAngle,Function.update,phase_add,phase_zero,neg_add,neg_neg,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow] <;> push_cast <;> ring
  exact G
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
def starWheelHighRows012345Slice10Table : Fin 4→List StarRawTerm := ![starWheelHighRows012345Slice10Deep0,starWheelHighRows012345Slice10Deep1,starWheelHighRows012345Slice10Deep2,starWheelHighRows012345Slice10Deep3]
def starWheelHighRows012345Slice10 : List StarRawTerm := (List.ofFn starWheelHighRows012345Slice10Table).flatten
theorem starWheelHighGap012345Slice10 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2) (h2 : v 5*v 6=v 15+(v 9)^2) :
  starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 1 0-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 1 0=starRawGap (Function.update v 0 1) θ starWheelHighRows012345Slice10 := by
  have H (l : Fin 4) : starWheelSlice6Deep (starWheelHighLocal012345Matrix v 0) 1 0 l-starWheelSlice6Deep (starWheelHighLocal012345Matrix v θ) 1 0 l=starRawGap (Function.update v 0 1) θ (starWheelHighRows012345Slice10Table l) := by
    fin_cases l
    · exact starWheelHighGap012345Slice10Deep0 v θ h0 h1 h2
    · exact starWheelHighGap012345Slice10Deep1 v θ h0 h1 h2
    · exact starWheelHighGap012345Slice10Deep2 v θ h0 h1 h2
    · exact starWheelHighGap012345Slice10Deep3 v θ h0 h1 h2
  rw [starWheelSlice6Deep_eq,starWheelSlice6Deep_eq]
  simp_rw [←Finset.sum_sub_distrib,H]
  simp only [starWheelHighRows012345Slice10,starRawGap_finconcat]
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
def starWheelHighRows012345Slice11 : List StarRawTerm := [⟨-1,⟨[0,0,0,0,0,0,10,11,12],[(1,1),(3,1),(5,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,9,10,11,12],[(1,1),(3,1),(4,1),(5,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,10,11,12],[(1,1),(2,1),(3,1),(5,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,9,10,11,12],[(1,1),(2,1),(3,1),(4,1),(5,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,10,11,12],[(0,1),(1,1),(3,1),(5,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,9,10,11,12],[(0,1),(1,1),(3,1),(4,1),(5,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,8,10,11,12],[(0,1),(1,1),(2,1),(3,1),(5,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,9,10,11,12],[(0,1),(1,1),(2,1),(3,1),(4,1),(5,1) ]⟩⟩]
theorem starWheelHighGap012345Slice11 (v : Fin 16→ℝ) (θ : Fin 6→ℝ)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) :
    starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 1 1-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 1 1 =
      starRawGap (Function.update v 0 1) θ starWheelHighRows012345Slice11 := by
  have G : starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 1 1-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 1 1 = starRawGap (Function.update v 0 1) θ starWheelHighRows012345Slice11 := by
    change ((-1:ℂ)^1)*(1-(v 7:ℂ)*phase ((0 : Fin 6→ℝ) 0))*(((-1:ℂ)^1)*((v 10:ℂ)*phase ((0 : Fin 6→ℝ) 1))*(((0)*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(1+(v 6:ℂ)+(v 12:ℂ))-(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(1-(v 9:ℂ)*phase ((0 : Fin 6→ℝ) 4))*(1-(v 9:ℂ)*phase (-((0 : Fin 6→ℝ) 4)))-(0)*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1+(v 6:ℂ)+(v 12:ℂ))+(0)*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(1-(v 9:ℂ)*phase ((0 : Fin 6→ℝ) 4))*(0)+(0)*(0)*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1-(v 9:ℂ)*phase (-((0 : Fin 6→ℝ) 4)))-(0)*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(0)-(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(1+(v 6:ℂ)+(v 12:ℂ))+(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(0)*(1-(v 9:ℂ)*phase ((0 : Fin 6→ℝ) 4))*(1-(v 9:ℂ)*phase (-((0 : Fin 6→ℝ) 4)))+(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*(1+(v 6:ℂ)+(v 12:ℂ))-(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(1-(v 9:ℂ)*phase ((0 : Fin 6→ℝ) 4))*((v 12:ℂ)*phase ((0 : Fin 6→ℝ) 5))-(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(0)*(0)*(1-(v 9:ℂ)*phase (-((0 : Fin 6→ℝ) 4)))+(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*((v 12:ℂ)*phase ((0 : Fin 6→ℝ) 5))+(0)*(0)*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1+(v 6:ℂ)+(v 12:ℂ))-(0)*(0)*(1-(v 9:ℂ)*phase ((0 : Fin 6→ℝ) 4))*(0)-(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1+(v 6:ℂ)+(v 12:ℂ))+(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(1-(v 9:ℂ)*phase ((0 : Fin 6→ℝ) 4))*((v 12:ℂ)*phase ((0 : Fin 6→ℝ) 5))+(0)*(0)*(0)*(0)-(0)*(0)*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*((v 12:ℂ)*phase ((0 : Fin 6→ℝ) 5))-(0)*(0)*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1-(v 9:ℂ)*phase (-((0 : Fin 6→ℝ) 4)))+(0)*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(0)+(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1-(v 9:ℂ)*phase (-((0 : Fin 6→ℝ) 4)))-(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*((v 12:ℂ)*phase ((0 : Fin 6→ℝ) 5))-(0)*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*(0)+(0)*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*((v 12:ℂ)*phase ((0 : Fin 6→ℝ) 5)))))-(((-1:ℂ)^1)*(1-(v 7:ℂ)*phase (θ 0))*(((-1:ℂ)^1)*((v 10:ℂ)*phase (θ 1))*(((0)*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(1+(v 6:ℂ)+(v 12:ℂ))-(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(1-(v 9:ℂ)*phase (θ 4))*(1-(v 9:ℂ)*phase (-(θ 4)))-(0)*((v 11:ℂ)*phase (θ 3))*((v 11:ℂ)*phase (-(θ 3)))*(1+(v 6:ℂ)+(v 12:ℂ))+(0)*((v 11:ℂ)*phase (θ 3))*(1-(v 9:ℂ)*phase (θ 4))*(0)+(0)*(0)*((v 11:ℂ)*phase (-(θ 3)))*(1-(v 9:ℂ)*phase (-(θ 4)))-(0)*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(0)-(1-(v 8:ℂ)*phase (θ 2))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(1+(v 6:ℂ)+(v 12:ℂ))+(1-(v 8:ℂ)*phase (θ 2))*(0)*(1-(v 9:ℂ)*phase (θ 4))*(1-(v 9:ℂ)*phase (-(θ 4)))+(1-(v 8:ℂ)*phase (θ 2))*((v 11:ℂ)*phase (θ 3))*(0)*(1+(v 6:ℂ)+(v 12:ℂ))-(1-(v 8:ℂ)*phase (θ 2))*((v 11:ℂ)*phase (θ 3))*(1-(v 9:ℂ)*phase (θ 4))*((v 12:ℂ)*phase (θ 5))-(1-(v 8:ℂ)*phase (θ 2))*(0)*(0)*(1-(v 9:ℂ)*phase (-(θ 4)))+(1-(v 8:ℂ)*phase (θ 2))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*((v 12:ℂ)*phase (θ 5))+(0)*(0)*((v 11:ℂ)*phase (-(θ 3)))*(1+(v 6:ℂ)+(v 12:ℂ))-(0)*(0)*(1-(v 9:ℂ)*phase (θ 4))*(0)-(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1+(v 6:ℂ)+(v 12:ℂ))+(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(1-(v 9:ℂ)*phase (θ 4))*((v 12:ℂ)*phase (θ 5))+(0)*(0)*(0)*(0)-(0)*(0)*((v 11:ℂ)*phase (-(θ 3)))*((v 12:ℂ)*phase (θ 5))-(0)*(0)*((v 11:ℂ)*phase (-(θ 3)))*(1-(v 9:ℂ)*phase (-(θ 4)))+(0)*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(0)+(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1-(v 9:ℂ)*phase (-(θ 4)))-(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*((v 12:ℂ)*phase (θ 5))-(0)*((v 11:ℂ)*phase (θ 3))*(0)*(0)+(0)*((v 11:ℂ)*phase (θ 3))*((v 11:ℂ)*phase (-(θ 3)))*((v 12:ℂ)*phase (θ 5)))))) = _
    simp [starWheelHighRows012345Slice11,starRawGap,starRawSum,starRawEval,starProd,starAngle,Function.update,phase_add,phase_zero,neg_add,neg_neg,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow] <;> push_cast <;> ring
  exact G
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
theorem starWheelHighZero012345Slice12 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 1 2-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 1 2=0 := by
  simp [starWheelSlice6,starWheelSlice5,starWheelHighLocal012345Matrix,Matrix.submatrix_apply,Fin.succAbove,Fin.succ]
theorem starWheelHighZero012345Slice13 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 1 3-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 1 3=0 := by
  simp [starWheelSlice6,starWheelSlice5,starWheelHighLocal012345Matrix,Matrix.submatrix_apply,Fin.succAbove,Fin.succ]
theorem starWheelHighZero012345Slice14 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 1 4-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 1 4=0 := by
  simp [starWheelSlice6,starWheelSlice5,starWheelHighLocal012345Matrix,Matrix.submatrix_apply,Fin.succAbove,Fin.succ]
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
def starWheelHighRows012345Row1 : Fin 5→List StarRawTerm := ![starWheelHighRows012345Slice10,starWheelHighRows012345Slice11,[],[],[]]
theorem starWheelHighGap012345Row1 (v : Fin 16→ℝ) (θ : Fin 6→ℝ)
  (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2) (h2 : v 5*v 6=v 15+(v 9)^2) (k : Fin 5) :
  starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 1 k-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 1 k=starRawGap (Function.update v 0 1) θ (starWheelHighRows012345Row1 k) := by
  fin_cases k
  · exact starWheelHighGap012345Slice10 v θ h0 h1 h2
  · exact starWheelHighGap012345Slice11 v θ h0 h1 h2
  · change starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 1 2-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 1 2=starRawGap (Function.update v 0 1) θ []
    simpa [starRawGap,starRawSum] using starWheelHighZero012345Slice12 v θ
  · change starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 1 3-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 1 3=starRawGap (Function.update v 0 1) θ []
    simpa [starRawGap,starRawSum] using starWheelHighZero012345Slice13 v θ
  · change starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 1 4-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 1 4=starRawGap (Function.update v 0 1) θ []
    simpa [starRawGap,starRawSum] using starWheelHighZero012345Slice14 v θ
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
def starWheelHighCanonical012345Chunk1 : List StarRawTerm := [⟨2,⟨[0,0,0,0,0,0,3,5,7],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,5,7,11],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,5,7,11,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,5,7,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,6,7],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,3,6,7,11],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,3,7,7,9],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,3,7,7,9,11],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,7,9],[(0,1),(1,0),(2,0),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,7,9],[(0,1),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,7,9,11],[(0,1),(1,0),(2,0),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,7,9,11],[(0,1),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,7,11],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,3,7,11,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,7,11,15],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,7,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,7,15],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,3,9],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,3,9,11],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,5,7],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,5,7,10],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,5,7,10,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,5,7,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,6,7],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,6,7,10],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,6,7,10,11],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,6,7,11],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,4,7,7,9],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,4,7,7,9,10],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,7,9],[(0,1),(1,0),(2,0),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,7,9],[(0,1),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,7,9,10],[(0,1),(1,0),(2,0),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,7,9,10],[(0,1),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,7,10,11],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,7,10,11,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,7,10,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,7,10,15],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,7,11],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,7,11,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,7,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,7,15],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,4,9],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,4,9,10],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,5,7,7,8],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,5,7,7,8,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,8],[(0,1),(1,0),(2,-1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,8],[(0,1),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,8,12],[(0,1),(1,0),(2,-1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,8,12],[(0,1),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,10],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,10,11],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,10,11,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,10,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,11],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,11,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,12,14],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,14],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,5,8],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,5,8,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,6,7,7,8],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,6,7,7,8,11],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,7,8],[(0,1),(1,0),(2,-1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,7,8],[(0,1),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,7,8,11],[(0,1),(1,0),(2,-1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,7,8,11],[(0,1),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,7,10],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,6,7,10,11],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,7,11],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,7,11,14],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,7,14],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,6,8],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,6,8,11],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,7,7,8,9],[(0,0),(1,0),(2,1),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,7,7,8,9],[(0,0),(1,0),(2,1),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,7,7,8,11],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,7,7,8,11,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,7,7,8,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,7,7,8,15],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,7,7,9,10],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,7,7,9,10,11],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,7,7,9,11],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,7,7,9,14],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,8,9],[(0,1),(1,0),(2,-1),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,8,9],[(0,1),(1,0),(2,-1),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,8,9],[(0,1),(1,0),(2,1),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,8,9],[(0,1),(1,0),(2,1),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,9,10,11,12],[(0,1),(1,1),(2,1),(3,1),(4,1),(5,1)]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,8,10,11,12],[(0,1),(1,1),(2,1),(3,1),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,8,11],[(0,1),(1,0),(2,-1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,8,11],[(0,1),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,8,11,12],[(0,1),(1,0),(2,-1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,8,11,12],[(0,1),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,8,12],[(0,1),(1,0),(2,-1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,8,12],[(0,1),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,8,15],[(0,1),(1,0),(2,-1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,8,15],[(0,1),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,9,10],[(0,1),(1,0),(2,0),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,9,10],[(0,1),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,9,10,11],[(0,1),(1,0),(2,0),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,9,10,11],[(0,1),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,9,10,11,12],[(0,1),(1,1),(2,0),(3,1),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,9,11],[(0,1),(1,0),(2,0),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,9,11],[(0,1),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,9,14],[(0,1),(1,0),(2,0),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,9,14],[(0,1),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,10,11],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,7,10,11,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,10,11,12],[(0,1),(1,1),(2,0),(3,1),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,10,11,15],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,10,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,10,15],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,11,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,11,12,14],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,11,14],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,11,15],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,12,14],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,14,15],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,8,9],[(0,0),(1,0),(2,1),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,8,9],[(0,0),(1,0),(2,1),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,9,10,11,12],[(0,0),(1,1),(2,1),(3,1),(4,1),(5,1)]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,10,11,12],[(0,0),(1,1),(2,1),(3,1),(4,0),(5,1)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,8,11],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,8,11,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,8,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,8,15],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,9,10],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,9,10,11],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,9,10,11,12],[(0,0),(1,1),(2,0),(3,1),(4,1),(5,1)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,9,11],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,9,14],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,10,11,12],[(0,0),(1,1),(2,0),(3,1),(4,0),(5,1)]⟩⟩]
theorem starWheelHighCanonical012345Chunk1_exact : starRawScalarNormalize (starPhaseGroupsExpand (starWheelCanonicalGroups (List.ofFn (starWheelHighRows012345Row1)).flatten))=starWheelHighCanonical012345Chunk1 := by decide +kernel
theorem starWheelHighCanonical012345Chunk1_gap_re (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
 (starRawGap v θ (List.ofFn (starWheelHighRows012345Row1)).flatten).re=(starRawGap v θ starWheelHighCanonical012345Chunk1).re := starWheelCanonical_eq_of_normalized v θ _ _ starWheelHighCanonical012345Chunk1_exact
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
theorem starWheelHighZero012345Slice20 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 2 0-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 2 0=0 := by
  simp [starWheelSlice6,starWheelSlice5,starWheelHighLocal012345Matrix,Matrix.submatrix_apply,Fin.succAbove,Fin.succ]
theorem starWheelHighZero012345Slice21 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 2 1-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 2 1=0 := by
  simp [starWheelSlice6,starWheelSlice5,starWheelHighLocal012345Matrix,Matrix.submatrix_apply,Fin.succAbove,Fin.succ]
theorem starWheelHighZero012345Slice22 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 2 2-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 2 2=0 := by
  simp [starWheelSlice6,starWheelSlice5,starWheelHighLocal012345Matrix,Matrix.submatrix_apply,Fin.succAbove,Fin.succ]
theorem starWheelHighZero012345Slice23 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 2 3-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 2 3=0 := by
  simp [starWheelSlice6,starWheelSlice5,starWheelHighLocal012345Matrix,Matrix.submatrix_apply,Fin.succAbove,Fin.succ]
theorem starWheelHighZero012345Slice24 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 2 4-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 2 4=0 := by
  simp [starWheelSlice6,starWheelSlice5,starWheelHighLocal012345Matrix,Matrix.submatrix_apply,Fin.succAbove,Fin.succ]
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
def starWheelHighRows012345Row2 : Fin 5→List StarRawTerm := ![[],[],[],[],[]]
theorem starWheelHighGap012345Row2 (v : Fin 16→ℝ) (θ : Fin 6→ℝ)
  (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2) (h2 : v 5*v 6=v 15+(v 9)^2) (k : Fin 5) :
  starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 2 k-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 2 k=starRawGap (Function.update v 0 1) θ (starWheelHighRows012345Row2 k) := by
  fin_cases k
  · change starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 2 0-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 2 0=starRawGap (Function.update v 0 1) θ []
    simpa [starRawGap,starRawSum] using starWheelHighZero012345Slice20 v θ
  · change starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 2 1-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 2 1=starRawGap (Function.update v 0 1) θ []
    simpa [starRawGap,starRawSum] using starWheelHighZero012345Slice21 v θ
  · change starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 2 2-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 2 2=starRawGap (Function.update v 0 1) θ []
    simpa [starRawGap,starRawSum] using starWheelHighZero012345Slice22 v θ
  · change starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 2 3-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 2 3=starRawGap (Function.update v 0 1) θ []
    simpa [starRawGap,starRawSum] using starWheelHighZero012345Slice23 v θ
  · change starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 2 4-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 2 4=starRawGap (Function.update v 0 1) θ []
    simpa [starRawGap,starRawSum] using starWheelHighZero012345Slice24 v θ
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
def starWheelHighCanonical012345Chunk2 : List StarRawTerm := []
theorem starWheelHighCanonical012345Chunk2_exact : starRawScalarNormalize (starPhaseGroupsExpand (starWheelCanonicalGroups ((List.ofFn (starWheelHighRows012345Row2)).flatten)))=starWheelHighCanonical012345Chunk2 := by decide +kernel
theorem starWheelHighCanonical012345Chunk2_gap_re (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
 (starRawGap v θ ((List.ofFn (starWheelHighRows012345Row2)).flatten)).re=(starRawGap v θ starWheelHighCanonical012345Chunk2).re := starWheelCanonical_eq_of_normalized v θ _ _ starWheelHighCanonical012345Chunk2_exact
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
theorem starWheelHighZero012345Slice30 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 3 0-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 3 0=0 := by
  simp [starWheelSlice6,starWheelSlice5,starWheelHighLocal012345Matrix,Matrix.submatrix_apply,Fin.succAbove,Fin.succ]
theorem starWheelHighZero012345Slice31 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 3 1-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 3 1=0 := by
  simp [starWheelSlice6,starWheelSlice5,starWheelHighLocal012345Matrix,Matrix.submatrix_apply,Fin.succAbove,Fin.succ]
theorem starWheelHighZero012345Slice32 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 3 2-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 3 2=0 := by
  simp [starWheelSlice6,starWheelSlice5,starWheelHighLocal012345Matrix,Matrix.submatrix_apply,Fin.succAbove,Fin.succ]
theorem starWheelHighZero012345Slice33 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 3 3-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 3 3=0 := by
  simp [starWheelSlice6,starWheelSlice5,starWheelHighLocal012345Matrix,Matrix.submatrix_apply,Fin.succAbove,Fin.succ]
theorem starWheelHighZero012345Slice34 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 3 4-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 3 4=0 := by
  simp [starWheelSlice6,starWheelSlice5,starWheelHighLocal012345Matrix,Matrix.submatrix_apply,Fin.succAbove,Fin.succ]
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
def starWheelHighRows012345Row3 : Fin 5→List StarRawTerm := ![[],[],[],[],[]]
theorem starWheelHighGap012345Row3 (v : Fin 16→ℝ) (θ : Fin 6→ℝ)
  (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2) (h2 : v 5*v 6=v 15+(v 9)^2) (k : Fin 5) :
  starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 3 k-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 3 k=starRawGap (Function.update v 0 1) θ (starWheelHighRows012345Row3 k) := by
  fin_cases k
  · change starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 3 0-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 3 0=starRawGap (Function.update v 0 1) θ []
    simpa [starRawGap,starRawSum] using starWheelHighZero012345Slice30 v θ
  · change starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 3 1-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 3 1=starRawGap (Function.update v 0 1) θ []
    simpa [starRawGap,starRawSum] using starWheelHighZero012345Slice31 v θ
  · change starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 3 2-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 3 2=starRawGap (Function.update v 0 1) θ []
    simpa [starRawGap,starRawSum] using starWheelHighZero012345Slice32 v θ
  · change starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 3 3-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 3 3=starRawGap (Function.update v 0 1) θ []
    simpa [starRawGap,starRawSum] using starWheelHighZero012345Slice33 v θ
  · change starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 3 4-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 3 4=starRawGap (Function.update v 0 1) θ []
    simpa [starRawGap,starRawSum] using starWheelHighZero012345Slice34 v θ
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
def starWheelHighCanonical012345Chunk3 : List StarRawTerm := []
theorem starWheelHighCanonical012345Chunk3_exact : starRawScalarNormalize (starPhaseGroupsExpand (starWheelCanonicalGroups ((List.ofFn (starWheelHighRows012345Row3)).flatten)))=starWheelHighCanonical012345Chunk3 := by decide +kernel
theorem starWheelHighCanonical012345Chunk3_gap_re (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
 (starRawGap v θ ((List.ofFn (starWheelHighRows012345Row3)).flatten)).re=(starRawGap v θ starWheelHighCanonical012345Chunk3).re := starWheelCanonical_eq_of_normalized v θ _ _ starWheelHighCanonical012345Chunk3_exact
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
theorem starWheelHighZero012345Slice40 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 4 0-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 4 0=0 := by
  simp [starWheelSlice6,starWheelSlice5,starWheelHighLocal012345Matrix,Matrix.submatrix_apply,Fin.succAbove,Fin.succ]
theorem starWheelHighZero012345Slice41 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 4 1-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 4 1=0 := by
  simp [starWheelSlice6,starWheelSlice5,starWheelHighLocal012345Matrix,Matrix.submatrix_apply,Fin.succAbove,Fin.succ]
theorem starWheelHighZero012345Slice42 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 4 2-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 4 2=0 := by
  simp [starWheelSlice6,starWheelSlice5,starWheelHighLocal012345Matrix,Matrix.submatrix_apply,Fin.succAbove,Fin.succ]
theorem starWheelHighZero012345Slice43 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 4 3-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 4 3=0 := by
  simp [starWheelSlice6,starWheelSlice5,starWheelHighLocal012345Matrix,Matrix.submatrix_apply,Fin.succAbove,Fin.succ]
theorem starWheelHighZero012345Slice44 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 4 4-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 4 4=0 := by
  simp [starWheelSlice6,starWheelSlice5,starWheelHighLocal012345Matrix,Matrix.submatrix_apply,Fin.succAbove,Fin.succ]
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
def starWheelHighRows012345Row4 : Fin 5→List StarRawTerm := ![[],[],[],[],[]]
theorem starWheelHighGap012345Row4 (v : Fin 16→ℝ) (θ : Fin 6→ℝ)
  (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2) (h2 : v 5*v 6=v 15+(v 9)^2) (k : Fin 5) :
  starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 4 k-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 4 k=starRawGap (Function.update v 0 1) θ (starWheelHighRows012345Row4 k) := by
  fin_cases k
  · change starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 4 0-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 4 0=starRawGap (Function.update v 0 1) θ []
    simpa [starRawGap,starRawSum] using starWheelHighZero012345Slice40 v θ
  · change starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 4 1-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 4 1=starRawGap (Function.update v 0 1) θ []
    simpa [starRawGap,starRawSum] using starWheelHighZero012345Slice41 v θ
  · change starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 4 2-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 4 2=starRawGap (Function.update v 0 1) θ []
    simpa [starRawGap,starRawSum] using starWheelHighZero012345Slice42 v θ
  · change starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 4 3-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 4 3=starRawGap (Function.update v 0 1) θ []
    simpa [starRawGap,starRawSum] using starWheelHighZero012345Slice43 v θ
  · change starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 4 4-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 4 4=starRawGap (Function.update v 0 1) θ []
    simpa [starRawGap,starRawSum] using starWheelHighZero012345Slice44 v θ
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
def starWheelHighCanonical012345Chunk4 : List StarRawTerm := []
theorem starWheelHighCanonical012345Chunk4_exact : starRawScalarNormalize (starPhaseGroupsExpand (starWheelCanonicalGroups ((List.ofFn (starWheelHighRows012345Row4)).flatten)))=starWheelHighCanonical012345Chunk4 := by decide +kernel
theorem starWheelHighCanonical012345Chunk4_gap_re (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
 (starRawGap v θ ((List.ofFn (starWheelHighRows012345Row4)).flatten)).re=(starRawGap v θ starWheelHighCanonical012345Chunk4).re := starWheelCanonical_eq_of_normalized v θ _ _ starWheelHighCanonical012345Chunk4_exact
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
def starWheelHighRows012345Slice50 : List StarRawTerm := [⟨-1,⟨[0,0,0,0,0,0,10,11,12],[(1,-1),(3,-1),(5,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,9,10,11,12],[(1,-1),(3,-1),(4,-1),(5,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,10,11,12],[(1,-1),(2,-1),(3,-1),(5,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,9,10,11,12],[(1,-1),(2,-1),(3,-1),(4,-1),(5,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,10,11,12],[(0,-1),(1,-1),(3,-1),(5,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,9,10,11,12],[(0,-1),(1,-1),(3,-1),(4,-1),(5,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,8,10,11,12],[(0,-1),(1,-1),(2,-1),(3,-1),(5,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,9,10,11,12],[(0,-1),(1,-1),(2,-1),(3,-1),(4,-1),(5,-1) ]⟩⟩]
theorem starWheelHighGap012345Slice50 (v : Fin 16→ℝ) (θ : Fin 6→ℝ)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) :
    starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 5 0-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 5 0 =
      starRawGap (Function.update v 0 1) θ starWheelHighRows012345Slice50 := by
  have G : starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 5 0-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 5 0 = starRawGap (Function.update v 0 1) θ starWheelHighRows012345Slice50 := by
    change ((-1:ℂ)^5)*((v 12:ℂ)*phase (-((0 : Fin 6→ℝ) 5)))*(((-1:ℂ)^0)*(1-(v 7:ℂ)*phase (-((0 : Fin 6→ℝ) 0)))*((((v 10:ℂ)*phase (-((0 : Fin 6→ℝ) 1)))*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1-(v 9:ℂ)*phase (-((0 : Fin 6→ℝ) 4)))-((v 10:ℂ)*phase (-((0 : Fin 6→ℝ) 1)))*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*(1+(v 5:ℂ)+(v 11:ℂ))*(0)-((v 10:ℂ)*phase (-((0 : Fin 6→ℝ) 1)))*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1-(v 9:ℂ)*phase (-((0 : Fin 6→ℝ) 4)))+((v 10:ℂ)*phase (-((0 : Fin 6→ℝ) 1)))*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(0)+((v 10:ℂ)*phase (-((0 : Fin 6→ℝ) 1)))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*(0)-((v 10:ℂ)*phase (-((0 : Fin 6→ℝ) 1)))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(0)-(1+(v 3:ℂ)+(v 10:ℂ))*(0)*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1-(v 9:ℂ)*phase (-((0 : Fin 6→ℝ) 4)))+(1+(v 3:ℂ)+(v 10:ℂ))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(0)+(1+(v 3:ℂ)+(v 10:ℂ))*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1-(v 9:ℂ)*phase (-((0 : Fin 6→ℝ) 4)))-(1+(v 3:ℂ)+(v 10:ℂ))*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(0)-(1+(v 3:ℂ)+(v 10:ℂ))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*(0)+(1+(v 3:ℂ)+(v 10:ℂ))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(0)+(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(0)*(0)*(1-(v 9:ℂ)*phase (-((0 : Fin 6→ℝ) 4)))-(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(0)-(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*(0)*(1-(v 9:ℂ)*phase (-((0 : Fin 6→ℝ) 4)))+(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*(1+(v 5:ℂ)+(v 11:ℂ))*(0)+(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*(0)-(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*(0)-(0)*(0)*(0)*(0)+(0)*(0)*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(0)+(0)*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*(0)*(0)-(0)*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(0)-(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(0)+(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(0))))-(((-1:ℂ)^5)*((v 12:ℂ)*phase (-(θ 5)))*(((-1:ℂ)^0)*(1-(v 7:ℂ)*phase (-(θ 0)))*((((v 10:ℂ)*phase (-(θ 1)))*(1-(v 8:ℂ)*phase (-(θ 2)))*((v 11:ℂ)*phase (-(θ 3)))*(1-(v 9:ℂ)*phase (-(θ 4)))-((v 10:ℂ)*phase (-(θ 1)))*(1-(v 8:ℂ)*phase (-(θ 2)))*(1+(v 5:ℂ)+(v 11:ℂ))*(0)-((v 10:ℂ)*phase (-(θ 1)))*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1-(v 9:ℂ)*phase (-(θ 4)))+((v 10:ℂ)*phase (-(θ 1)))*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(0)+((v 10:ℂ)*phase (-(θ 1)))*((v 11:ℂ)*phase (θ 3))*(0)*(0)-((v 10:ℂ)*phase (-(θ 1)))*((v 11:ℂ)*phase (θ 3))*((v 11:ℂ)*phase (-(θ 3)))*(0)-(1+(v 3:ℂ)+(v 10:ℂ))*(0)*((v 11:ℂ)*phase (-(θ 3)))*(1-(v 9:ℂ)*phase (-(θ 4)))+(1+(v 3:ℂ)+(v 10:ℂ))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(0)+(1+(v 3:ℂ)+(v 10:ℂ))*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1-(v 9:ℂ)*phase (-(θ 4)))-(1+(v 3:ℂ)+(v 10:ℂ))*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(0)-(1+(v 3:ℂ)+(v 10:ℂ))*((v 11:ℂ)*phase (θ 3))*(0)*(0)+(1+(v 3:ℂ)+(v 10:ℂ))*((v 11:ℂ)*phase (θ 3))*((v 11:ℂ)*phase (-(θ 3)))*(0)+(1-(v 8:ℂ)*phase (θ 2))*(0)*(0)*(1-(v 9:ℂ)*phase (-(θ 4)))-(1-(v 8:ℂ)*phase (θ 2))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(0)-(1-(v 8:ℂ)*phase (θ 2))*(1-(v 8:ℂ)*phase (-(θ 2)))*(0)*(1-(v 9:ℂ)*phase (-(θ 4)))+(1-(v 8:ℂ)*phase (θ 2))*(1-(v 8:ℂ)*phase (-(θ 2)))*(1+(v 5:ℂ)+(v 11:ℂ))*(0)+(1-(v 8:ℂ)*phase (θ 2))*((v 11:ℂ)*phase (θ 3))*(0)*(0)-(1-(v 8:ℂ)*phase (θ 2))*((v 11:ℂ)*phase (θ 3))*(0)*(0)-(0)*(0)*(0)*(0)+(0)*(0)*((v 11:ℂ)*phase (-(θ 3)))*(0)+(0)*(1-(v 8:ℂ)*phase (-(θ 2)))*(0)*(0)-(0)*(1-(v 8:ℂ)*phase (-(θ 2)))*((v 11:ℂ)*phase (-(θ 3)))*(0)-(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(0)+(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(0))))) = _
    simp [starWheelHighRows012345Slice50,starRawGap,starRawSum,starRawEval,starProd,starAngle,Function.update,phase_add,phase_zero,neg_add,neg_neg,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow] <;> push_cast <;> ring
  exact G
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
def starWheelHighRows012345Slice51 : List StarRawTerm := [⟨-1,⟨[0,0,0,0,0,0,8,12,12],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,12,12],[(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,11,12,12],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,11,12,12],[(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,10,12,12],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,10,12,12],[(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,10,11,12,12],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,10,11,12,12],[(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,5,8,12,12],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,5,8,12,12],[(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,5,8,10,12,12],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,5,8,10,12,12],[(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,2,8,12,12],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,2,8,12,12],[(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,2,8,11,12,12],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,2,8,11,12,12],[(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,2,5,8,12,12],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,2,5,8,12,12],[(2,1) ]⟩⟩]
theorem starWheelHighGap012345Slice51 (v : Fin 16→ℝ) (θ : Fin 6→ℝ)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) :
    starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 5 1-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 5 1 =
      starRawGap (Function.update v 0 1) θ starWheelHighRows012345Slice51 := by
  let Q2 : ℂ := ((-1)*phase (-(θ 5))*phase (θ 5)*((v 12:ℂ))^2*((v 8:ℂ))^2*(1+(v 10:ℂ)+(v 2:ℂ))*(1+(v 11:ℂ)+(v 5:ℂ)))
  let Q3 : ℂ := ((-1)*phase (-(θ 5))*phase (θ 5)*((v 11:ℂ))^2*((v 12:ℂ))^2*(1+(v 10:ℂ)+(v 2:ℂ))*(1+(v 10:ℂ)+(v 3:ℂ)))
  let Q5 : ℂ := (((v 12:ℂ))^2*(1+(v 10:ℂ)+(v 2:ℂ))*((v 10:ℂ)+(v 11:ℂ)+(v 3:ℂ)+(v 4:ℂ)+((-1)*((v 8:ℂ))^2)+((v 10:ℂ)*(v 4:ℂ))+((v 10:ℂ)*(v 5:ℂ))+((v 11:ℂ)*(v 4:ℂ))+((v 11:ℂ)*(v 5:ℂ))+((v 3:ℂ)*(v 4:ℂ))+((v 3:ℂ)*(v 5:ℂ))+((v 4:ℂ)*(v 5:ℂ))+((v 8:ℂ)*phase (-(θ 2)))+((v 8:ℂ)*phase (θ 2))+((-1)*(v 11:ℂ)*((v 8:ℂ))^2)+((-1)*(v 5:ℂ)*((v 8:ℂ))^2)+(2*(v 10:ℂ)*(v 11:ℂ))+(2*(v 11:ℂ)*(v 3:ℂ))+((v 10:ℂ)*(v 11:ℂ)*(v 4:ℂ))+((v 10:ℂ)*(v 11:ℂ)*(v 5:ℂ))+((v 10:ℂ)*(v 4:ℂ)*(v 5:ℂ))+((v 11:ℂ)*(v 3:ℂ)*(v 4:ℂ))+((v 11:ℂ)*(v 3:ℂ)*(v 5:ℂ))+((v 11:ℂ)*(v 8:ℂ)*phase (-(θ 2)))+((v 11:ℂ)*(v 8:ℂ)*phase (θ 2))+((v 3:ℂ)*(v 4:ℂ)*(v 5:ℂ))+((v 5:ℂ)*(v 8:ℂ)*phase (-(θ 2)))+((v 5:ℂ)*(v 8:ℂ)*phase (θ 2))))
  have G : starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 5 1-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 5 1 = starRawGap (Function.update v 0 1) θ starWheelHighRows012345Slice51+Q2*(phase (θ 2)*phase (-(θ 2))-1)+Q3*(phase (θ 3)*phase (-(θ 3))-1)+Q5*(phase (θ 5)*phase (-(θ 5))-1) := by
    change ((-1:ℂ)^5)*((v 12:ℂ)*phase (-((0 : Fin 6→ℝ) 5)))*(((-1:ℂ)^1)*(1+(v 2:ℂ)+(v 10:ℂ))*(((0)*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1-(v 9:ℂ)*phase (-((0 : Fin 6→ℝ) 4)))-(0)*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*(1+(v 5:ℂ)+(v 11:ℂ))*(0)-(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1-(v 9:ℂ)*phase (-((0 : Fin 6→ℝ) 4)))+(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(0)+(0)*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*(0)-(0)*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(0)-(1+(v 3:ℂ)+(v 10:ℂ))*(0)*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1-(v 9:ℂ)*phase (-((0 : Fin 6→ℝ) 4)))+(1+(v 3:ℂ)+(v 10:ℂ))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(0)+(1+(v 3:ℂ)+(v 10:ℂ))*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1-(v 9:ℂ)*phase (-((0 : Fin 6→ℝ) 4)))-(1+(v 3:ℂ)+(v 10:ℂ))*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*((v 12:ℂ)*phase ((0 : Fin 6→ℝ) 5))-(1+(v 3:ℂ)+(v 10:ℂ))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*(0)+(1+(v 3:ℂ)+(v 10:ℂ))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*((v 12:ℂ)*phase ((0 : Fin 6→ℝ) 5))+(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(0)*(0)*(1-(v 9:ℂ)*phase (-((0 : Fin 6→ℝ) 4)))-(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(0)-(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*(0)*(1-(v 9:ℂ)*phase (-((0 : Fin 6→ℝ) 4)))+(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*(1+(v 5:ℂ)+(v 11:ℂ))*((v 12:ℂ)*phase ((0 : Fin 6→ℝ) 5))+(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*(0)-(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*((v 12:ℂ)*phase ((0 : Fin 6→ℝ) 5))-(0)*(0)*(0)*(0)+(0)*(0)*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(0)+(0)*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*(0)*(0)-(0)*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*((v 12:ℂ)*phase ((0 : Fin 6→ℝ) 5))-(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(0)+(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*((v 12:ℂ)*phase ((0 : Fin 6→ℝ) 5)))))-(((-1:ℂ)^5)*((v 12:ℂ)*phase (-(θ 5)))*(((-1:ℂ)^1)*(1+(v 2:ℂ)+(v 10:ℂ))*(((0)*(1-(v 8:ℂ)*phase (-(θ 2)))*((v 11:ℂ)*phase (-(θ 3)))*(1-(v 9:ℂ)*phase (-(θ 4)))-(0)*(1-(v 8:ℂ)*phase (-(θ 2)))*(1+(v 5:ℂ)+(v 11:ℂ))*(0)-(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1-(v 9:ℂ)*phase (-(θ 4)))+(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(0)+(0)*((v 11:ℂ)*phase (θ 3))*(0)*(0)-(0)*((v 11:ℂ)*phase (θ 3))*((v 11:ℂ)*phase (-(θ 3)))*(0)-(1+(v 3:ℂ)+(v 10:ℂ))*(0)*((v 11:ℂ)*phase (-(θ 3)))*(1-(v 9:ℂ)*phase (-(θ 4)))+(1+(v 3:ℂ)+(v 10:ℂ))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(0)+(1+(v 3:ℂ)+(v 10:ℂ))*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1-(v 9:ℂ)*phase (-(θ 4)))-(1+(v 3:ℂ)+(v 10:ℂ))*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*((v 12:ℂ)*phase (θ 5))-(1+(v 3:ℂ)+(v 10:ℂ))*((v 11:ℂ)*phase (θ 3))*(0)*(0)+(1+(v 3:ℂ)+(v 10:ℂ))*((v 11:ℂ)*phase (θ 3))*((v 11:ℂ)*phase (-(θ 3)))*((v 12:ℂ)*phase (θ 5))+(1-(v 8:ℂ)*phase (θ 2))*(0)*(0)*(1-(v 9:ℂ)*phase (-(θ 4)))-(1-(v 8:ℂ)*phase (θ 2))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(0)-(1-(v 8:ℂ)*phase (θ 2))*(1-(v 8:ℂ)*phase (-(θ 2)))*(0)*(1-(v 9:ℂ)*phase (-(θ 4)))+(1-(v 8:ℂ)*phase (θ 2))*(1-(v 8:ℂ)*phase (-(θ 2)))*(1+(v 5:ℂ)+(v 11:ℂ))*((v 12:ℂ)*phase (θ 5))+(1-(v 8:ℂ)*phase (θ 2))*((v 11:ℂ)*phase (θ 3))*(0)*(0)-(1-(v 8:ℂ)*phase (θ 2))*((v 11:ℂ)*phase (θ 3))*(0)*((v 12:ℂ)*phase (θ 5))-(0)*(0)*(0)*(0)+(0)*(0)*((v 11:ℂ)*phase (-(θ 3)))*(0)+(0)*(1-(v 8:ℂ)*phase (-(θ 2)))*(0)*(0)-(0)*(1-(v 8:ℂ)*phase (-(θ 2)))*((v 11:ℂ)*phase (-(θ 3)))*((v 12:ℂ)*phase (θ 5))-(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(0)+(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*((v 12:ℂ)*phase (θ 5)))))) = _
    simp [starWheelHighRows012345Slice51,Q2,Q3,Q5,starRawGap,starRawSum,starRawEval,starProd,starAngle,Function.update,phase_add,phase_zero,neg_add,neg_neg,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow] <;> push_cast <;> ring
  have R2 : phase (θ 2)*phase (-(θ 2))-1=0 := by rw [phase_unit,sub_self]
  have R3 : phase (θ 3)*phase (-(θ 3))-1=0 := by rw [phase_unit,sub_self]
  have R5 : phase (θ 5)*phase (-(θ 5))-1=0 := by rw [phase_unit,sub_self]
  simpa only [R2,R3,R5,mul_zero,add_zero,zero_add] using G
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
def starWheelHighRows012345Slice52 : List StarRawTerm := []
theorem starWheelHighGap012345Slice52 (v : Fin 16→ℝ) (θ : Fin 6→ℝ)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) :
    starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 5 2-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 5 2 =
      starRawGap (Function.update v 0 1) θ starWheelHighRows012345Slice52 := by
  let Q1 : ℂ := (phase (-(θ 5))*phase (θ 5)*((v 10:ℂ))^2*((v 12:ℂ))^2*((-1)+((-1)*(v 4:ℂ))+((-1)*(v 5:ℂ))+((-1)*((v 11:ℂ))^2)+((-2)*(v 11:ℂ))+((-1)*(v 11:ℂ)*(v 4:ℂ))+((-1)*(v 11:ℂ)*(v 5:ℂ))+((-1)*(v 4:ℂ)*(v 5:ℂ))+(phase (-(θ 3))*phase (θ 3)*((v 11:ℂ))^2)))
  let Q3 : ℂ := (phase (-(θ 5))*phase (θ 5)*((v 10:ℂ))^2*((v 11:ℂ))^2*((v 12:ℂ))^2)
  let Q5 : ℂ := ((-1)*((v 10:ℂ))^2*((v 12:ℂ))^2*(1+(v 4:ℂ)+(v 5:ℂ)+(2*(v 11:ℂ))+((v 11:ℂ)*(v 4:ℂ))+((v 11:ℂ)*(v 5:ℂ))+((v 4:ℂ)*(v 5:ℂ))))
  have G : starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 5 2-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 5 2 = starRawGap (Function.update v 0 1) θ starWheelHighRows012345Slice52+Q1*(phase (θ 1)*phase (-(θ 1))-1)+Q3*(phase (θ 3)*phase (-(θ 3))-1)+Q5*(phase (θ 5)*phase (-(θ 5))-1) := by
    change ((-1:ℂ)^5)*((v 12:ℂ)*phase (-((0 : Fin 6→ℝ) 5)))*(((-1:ℂ)^2)*((v 10:ℂ)*phase ((0 : Fin 6→ℝ) 1))*(((0)*(0)*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1-(v 9:ℂ)*phase (-((0 : Fin 6→ℝ) 4)))-(0)*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(0)-(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1-(v 9:ℂ)*phase (-((0 : Fin 6→ℝ) 4)))+(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(0)+(0)*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*(0)-(0)*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(0)-((v 10:ℂ)*phase (-((0 : Fin 6→ℝ) 1)))*(0)*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1-(v 9:ℂ)*phase (-((0 : Fin 6→ℝ) 4)))+((v 10:ℂ)*phase (-((0 : Fin 6→ℝ) 1)))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(0)+((v 10:ℂ)*phase (-((0 : Fin 6→ℝ) 1)))*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1-(v 9:ℂ)*phase (-((0 : Fin 6→ℝ) 4)))-((v 10:ℂ)*phase (-((0 : Fin 6→ℝ) 1)))*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*((v 12:ℂ)*phase ((0 : Fin 6→ℝ) 5))-((v 10:ℂ)*phase (-((0 : Fin 6→ℝ) 1)))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*(0)+((v 10:ℂ)*phase (-((0 : Fin 6→ℝ) 1)))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*((v 12:ℂ)*phase ((0 : Fin 6→ℝ) 5))+(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(0)*(0)*(1-(v 9:ℂ)*phase (-((0 : Fin 6→ℝ) 4)))-(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(0)-(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(0)*(0)*(1-(v 9:ℂ)*phase (-((0 : Fin 6→ℝ) 4)))+(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*((v 12:ℂ)*phase ((0 : Fin 6→ℝ) 5))+(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*(0)-(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*((v 12:ℂ)*phase ((0 : Fin 6→ℝ) 5))-(0)*(0)*(0)*(0)+(0)*(0)*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(0)+(0)*(0)*(0)*(0)-(0)*(0)*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*((v 12:ℂ)*phase ((0 : Fin 6→ℝ) 5))-(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(0)+(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*((v 12:ℂ)*phase ((0 : Fin 6→ℝ) 5)))))-(((-1:ℂ)^5)*((v 12:ℂ)*phase (-(θ 5)))*(((-1:ℂ)^2)*((v 10:ℂ)*phase (θ 1))*(((0)*(0)*((v 11:ℂ)*phase (-(θ 3)))*(1-(v 9:ℂ)*phase (-(θ 4)))-(0)*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(0)-(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1-(v 9:ℂ)*phase (-(θ 4)))+(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(0)+(0)*((v 11:ℂ)*phase (θ 3))*(0)*(0)-(0)*((v 11:ℂ)*phase (θ 3))*((v 11:ℂ)*phase (-(θ 3)))*(0)-((v 10:ℂ)*phase (-(θ 1)))*(0)*((v 11:ℂ)*phase (-(θ 3)))*(1-(v 9:ℂ)*phase (-(θ 4)))+((v 10:ℂ)*phase (-(θ 1)))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(0)+((v 10:ℂ)*phase (-(θ 1)))*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1-(v 9:ℂ)*phase (-(θ 4)))-((v 10:ℂ)*phase (-(θ 1)))*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*((v 12:ℂ)*phase (θ 5))-((v 10:ℂ)*phase (-(θ 1)))*((v 11:ℂ)*phase (θ 3))*(0)*(0)+((v 10:ℂ)*phase (-(θ 1)))*((v 11:ℂ)*phase (θ 3))*((v 11:ℂ)*phase (-(θ 3)))*((v 12:ℂ)*phase (θ 5))+(1-(v 8:ℂ)*phase (θ 2))*(0)*(0)*(1-(v 9:ℂ)*phase (-(θ 4)))-(1-(v 8:ℂ)*phase (θ 2))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(0)-(1-(v 8:ℂ)*phase (θ 2))*(0)*(0)*(1-(v 9:ℂ)*phase (-(θ 4)))+(1-(v 8:ℂ)*phase (θ 2))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*((v 12:ℂ)*phase (θ 5))+(1-(v 8:ℂ)*phase (θ 2))*((v 11:ℂ)*phase (θ 3))*(0)*(0)-(1-(v 8:ℂ)*phase (θ 2))*((v 11:ℂ)*phase (θ 3))*(0)*((v 12:ℂ)*phase (θ 5))-(0)*(0)*(0)*(0)+(0)*(0)*((v 11:ℂ)*phase (-(θ 3)))*(0)+(0)*(0)*(0)*(0)-(0)*(0)*((v 11:ℂ)*phase (-(θ 3)))*((v 12:ℂ)*phase (θ 5))-(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(0)+(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*((v 12:ℂ)*phase (θ 5)))))) = _
    simp [starWheelHighRows012345Slice52,Q1,Q3,Q5,starRawGap,starRawSum,starRawEval,starProd,starAngle,Function.update,phase_add,phase_zero,neg_add,neg_neg,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow] <;> push_cast <;> ring
  have R1 : phase (θ 1)*phase (-(θ 1))-1=0 := by rw [phase_unit,sub_self]
  have R3 : phase (θ 3)*phase (-(θ 3))-1=0 := by rw [phase_unit,sub_self]
  have R5 : phase (θ 5)*phase (-(θ 5))-1=0 := by rw [phase_unit,sub_self]
  simpa only [R1,R3,R5,mul_zero,add_zero,zero_add] using G
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
theorem starWheelHighZero012345Slice53 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 5 3-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 5 3=0 := by
  simp [starWheelSlice6,starWheelSlice5,starWheelHighLocal012345Matrix,Matrix.submatrix_apply,Fin.succAbove,Fin.succ]
theorem starWheelHighZero012345Slice54 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 5 4-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 5 4=0 := by
  simp [starWheelSlice6,starWheelSlice5,starWheelHighLocal012345Matrix,Matrix.submatrix_apply,Fin.succAbove,Fin.succ]
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
def starWheelHighRows012345Row5 : Fin 5→List StarRawTerm := ![starWheelHighRows012345Slice50,starWheelHighRows012345Slice51,starWheelHighRows012345Slice52,[],[]]
theorem starWheelHighGap012345Row5 (v : Fin 16→ℝ) (θ : Fin 6→ℝ)
  (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2) (h2 : v 5*v 6=v 15+(v 9)^2) (k : Fin 5) :
  starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 5 k-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 5 k=starRawGap (Function.update v 0 1) θ (starWheelHighRows012345Row5 k) := by
  fin_cases k
  · exact starWheelHighGap012345Slice50 v θ h0 h1 h2
  · exact starWheelHighGap012345Slice51 v θ h0 h1 h2
  · exact starWheelHighGap012345Slice52 v θ h0 h1 h2
  · change starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 5 3-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 5 3=starRawGap (Function.update v 0 1) θ []
    simpa [starRawGap,starRawSum] using starWheelHighZero012345Slice53 v θ
  · change starWheelSlice6 (starWheelHighLocal012345Matrix v 0) 5 4-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) 5 4=starRawGap (Function.update v 0 1) θ []
    simpa [starRawGap,starRawSum] using starWheelHighZero012345Slice54 v θ
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
def starWheelHighCanonical012345Chunk5 : List StarRawTerm := [⟨-2,⟨[0,0,0,0,0,0,2,5,8,12,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,2,8,11,12,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,2,8,12,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,5,8,10,12,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,5,8,12,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,9,10,11,12],[(0,1),(1,1),(2,1),(3,1),(4,1),(5,1)]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,8,10,11,12],[(0,1),(1,1),(2,1),(3,1),(4,0),(5,1)]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,9,10,11,12],[(0,1),(1,1),(2,0),(3,1),(4,1),(5,1)]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,10,11,12],[(0,1),(1,1),(2,0),(3,1),(4,0),(5,1)]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,9,10,11,12],[(0,0),(1,1),(2,1),(3,1),(4,1),(5,1)]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,10,11,12],[(0,0),(1,1),(2,1),(3,1),(4,0),(5,1)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,8,10,11,12,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,8,10,12,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,8,11,12,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,8,12,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,9,10,11,12],[(0,0),(1,1),(2,0),(3,1),(4,1),(5,1)]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,10,11,12],[(0,0),(1,1),(2,0),(3,1),(4,0),(5,1)]⟩⟩]
theorem starWheelHighCanonical012345Chunk5_exact : starRawScalarNormalize (starPhaseGroupsExpand (starWheelCanonicalGroups ((List.ofFn (starWheelHighRows012345Row5)).flatten)))=starWheelHighCanonical012345Chunk5 := by decide +kernel
theorem starWheelHighCanonical012345Chunk5_gap_re (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
 (starRawGap v θ ((List.ofFn (starWheelHighRows012345Row5)).flatten)).re=(starRawGap v θ starWheelHighCanonical012345Chunk5).re := starWheelCanonical_eq_of_normalized v θ _ _ starWheelHighCanonical012345Chunk5_exact
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
def starWheelHighRows012345Table : Fin 6→Fin 5→List StarRawTerm := ![starWheelHighRows012345Row0,starWheelHighRows012345Row1,starWheelHighRows012345Row2,starWheelHighRows012345Row3,starWheelHighRows012345Row4,starWheelHighRows012345Row5]
def starWheelHighRows012345 : List StarRawTerm := (List.ofFn fun j => (List.ofFn (starWheelHighRows012345Table j)).flatten).flatten
theorem starWheelHighGap012345Slice (v : Fin 16→ℝ) (θ : Fin 6→ℝ) (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2) (h2 : v 5*v 6=v 15+(v 9)^2) (j : Fin 6) (k : Fin 5) :
 starWheelSlice6 (starWheelHighLocal012345Matrix v 0) j k-starWheelSlice6 (starWheelHighLocal012345Matrix v θ) j k=starRawGap (Function.update v 0 1) θ (starWheelHighRows012345Table j k) := by
  fin_cases j
  · exact starWheelHighGap012345Row0 v θ h0 h1 h2 k
  · exact starWheelHighGap012345Row1 v θ h0 h1 h2 k
  · exact starWheelHighGap012345Row2 v θ h0 h1 h2 k
  · exact starWheelHighGap012345Row3 v θ h0 h1 h2 k
  · exact starWheelHighGap012345Row4 v θ h0 h1 h2 k
  · exact starWheelHighGap012345Row5 v θ h0 h1 h2 k
theorem starWheelHighGap012345 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2) (h2 : v 5*v 6=v 15+(v 9)^2) :
  (starWheelHighLocal012345Matrix v 0).det-(starWheelHighLocal012345Matrix v θ).det=starRawGap (Function.update v 0 1) θ starWheelHighRows012345 := by
  rw [starWheelDetSix_slices,starWheelDetSix_slices]
  simp_rw [←Finset.sum_sub_distrib,starWheelHighGap012345Slice v θ h0 h1 h2]
  simp only [starWheelHighRows012345,starRawGap_finconcat]
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open scoped BigOperators
def starWheelHighCanonical012345Table : Fin 6→List StarRawTerm := ![starWheelHighCanonical012345Chunk0,starWheelHighCanonical012345Chunk1,starWheelHighCanonical012345Chunk2,starWheelHighCanonical012345Chunk3,starWheelHighCanonical012345Chunk4,starWheelHighCanonical012345Chunk5]
def starWheelHighCanonical012345 : List StarRawTerm := (List.ofFn starWheelHighCanonical012345Table).flatten
theorem starWheelHighCanonical012345_gap_re (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
 (starRawGap v θ starWheelHighRows012345).re=(starRawGap v θ starWheelHighCanonical012345).re := by
  unfold starWheelHighRows012345 starWheelHighCanonical012345
  rw [starRawGap_finconcat v θ (fun j : Fin 6 => (List.ofFn (starWheelHighRows012345Table j)).flatten),
    starRawGap_finconcat v θ starWheelHighCanonical012345Table]
  simp only [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  fin_cases j
  · exact starWheelHighCanonical012345Chunk0_gap_re v θ
  · exact starWheelHighCanonical012345Chunk1_gap_re v θ
  · exact starWheelHighCanonical012345Chunk2_gap_re v θ
  · exact starWheelHighCanonical012345Chunk3_gap_re v θ
  · exact starWheelHighCanonical012345Chunk4_gap_re v θ
  · exact starWheelHighCanonical012345Chunk5_gap_re v θ
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
def starWheelHighRows012346Slice00 : List StarRawTerm := [⟨1,⟨[0,0,0,0,0,0,10,11],[(3,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,10,11],[(3,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,10,11,13],[(3,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,10,11,13],[(3,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,10,11,12],[(3,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,10,11,12],[(3,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,10,10,11],[(3,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,10,10,11],[(3,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,10,10,11,12],[(3,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,10,10,11,12],[(3,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,13],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,13],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,12],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,12],[(2,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,11],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,11],[(2,-1),(3,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,11],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,11],[(2,1),(3,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,11,13],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,11,13],[(2,-1),(3,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,11,13],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,11,13],[(2,1),(3,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,11,12],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,11,12],[(2,-1),(3,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,11,12],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,11,12],[(2,1),(3,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,10],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,10],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,10,12],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,10,12],[(2,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,10,11],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,10,11],[(2,-1),(3,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,10,11],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,10,11],[(2,1),(3,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,10,11,12],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,10,11,12],[(2,-1),(3,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,10,11,12],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,10,11,12],[(2,1),(3,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,7,10,11],[(3,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,7,10,11],[(3,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,7,8],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,7,8],[(2,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,7,8,11],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,7,8,11],[(2,-1),(3,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,7,8,11],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,7,8,11],[(2,1),(3,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,8],[(2,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,8],[(2,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,8,13],[(2,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,8,13],[(2,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,8,12],[(2,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,8,12],[(2,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,8,10],[(2,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,8,10],[(2,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,8,10,12],[(2,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,8,10,12],[(2,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,7,8],[(2,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,7,8],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,11],[(3,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,11],[(3,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,11,13],[(3,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,11,13],[(3,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,11,12],[(3,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,11,12],[(3,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,10,11],[(3,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,10,11],[(3,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,10,11,12],[(3,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,10,11,12],[(3,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,7,7,11],[(3,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,7,7,11],[(3,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,10,11],[(3,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,10,11],[(3,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,10,11,12],[(3,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,10,11,12],[(3,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,8],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,8],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,8,12],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,8,12],[(2,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,8,11],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,8,11],[(2,-1),(3,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,8,11],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,8,11],[(2,1),(3,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,8,11,12],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,8,11,12],[(2,-1),(3,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,8,11,12],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,8,11,12],[(2,1),(3,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,5,8],[(2,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,5,8],[(2,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,5,8,12],[(2,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,5,8,12],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,3,11],[(3,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,3,11],[(3,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,3,11,12],[(3,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,2,3,11,12],[(3,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,10,11],[(3,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,10,11],[(3,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,10,10,11],[(3,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,10,10,11],[(3,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,8],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,8],[(2,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,8,11],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,8,11],[(2,-1),(3,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,8,11],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,8,11],[(2,1),(3,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,8,10],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,8,10],[(2,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,8,10,11],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,8,10,11],[(2,-1),(3,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,8,10,11],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,8,10,11],[(2,1),(3,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,5,8],[(2,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,5,8],[(2,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,5,8,10],[(2,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,5,8,10],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,3,11],[(3,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,3,11],[(3,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,3,10,11],[(3,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,3,10,11],[(3,1) ]⟩⟩]
theorem starWheelHighGap012346Slice00 (v : Fin 16→ℝ) (θ : Fin 6→ℝ)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) :
    starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 0 0-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 0 0 =
      starRawGap (Function.update v 0 1) θ starWheelHighRows012346Slice00 := by
  let Q2 : ℂ := (((v 8:ℂ))^2*(1+(v 1:ℂ)+(v 12:ℂ))*(1+(v 10:ℂ)+(v 2:ℂ))*(2+(3*(v 11:ℂ))+(3*(v 5:ℂ))))
  let Q3 : ℂ := (((v 11:ℂ))^2*(1+(v 1:ℂ)+(v 12:ℂ))*(1+(v 10:ℂ)+(v 2:ℂ))*(2+(3*(v 10:ℂ))+(3*(v 3:ℂ))))
  let Q6 : ℂ := ((2*(v 8:ℂ))+((-1)*(v 8:ℂ)*phase (-(θ 2)))+((-1)*(v 8:ℂ)*phase (θ 2))+(2*(v 10:ℂ)*(v 11:ℂ))+(2*(v 11:ℂ)*(v 3:ℂ))+(4*(v 5:ℂ)*(v 8:ℂ))+(6*(v 11:ℂ)*(v 8:ℂ))+((-1)*(v 10:ℂ)*(v 11:ℂ)*phase (-(θ 3)))+((-1)*(v 10:ℂ)*(v 11:ℂ)*phase (θ 3))+((-1)*(v 11:ℂ)*(v 3:ℂ)*phase (-(θ 3)))+((-1)*(v 11:ℂ)*(v 3:ℂ)*phase (θ 3))+((-2)*(v 11:ℂ)*(v 8:ℂ)*phase (-(θ 2)))+((-2)*(v 11:ℂ)*(v 8:ℂ)*phase (θ 2))+((-2)*(v 5:ℂ)*(v 8:ℂ)*phase (-(θ 2)))+((-2)*(v 5:ℂ)*(v 8:ℂ)*phase (θ 2))+((-1)*(v 11:ℂ)*(v 8:ℂ)*phase (-(θ 2))*phase (-(θ 3)))+((-1)*(v 11:ℂ)*(v 8:ℂ)*phase (θ 2)*phase (θ 3)))
  have G : starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 0 0-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 0 0 = starRawGap (Function.update v 0 1) θ starWheelHighRows012346Slice00+Q2*(phase (θ 2)*phase (-(θ 2))-1)+Q3*(phase (θ 3)*phase (-(θ 3))-1)+Q6*((v 1:ℂ)*(v 2:ℂ)-(v 13:ℂ)-(v 7:ℂ)^2) := by
    change ((-1:ℂ)^0)*(1+(v 1:ℂ)+(v 12:ℂ))*(((-1:ℂ)^0)*(1+(v 2:ℂ)+(v 10:ℂ))*(((1+(v 3:ℂ)+(v 10:ℂ))*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(3)-(1+(v 3:ℂ)+(v 10:ℂ))*(1+(v 4:ℂ)+(v 11:ℂ))*(1)*(1)-(1+(v 3:ℂ)+(v 10:ℂ))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(3)+(1+(v 3:ℂ)+(v 10:ℂ))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(1)*(1)+(1+(v 3:ℂ)+(v 10:ℂ))*(1)*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1)-(1+(v 3:ℂ)+(v 10:ℂ))*(1)*(1+(v 5:ℂ)+(v 11:ℂ))*(1)-(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*(1+(v 5:ℂ)+(v 11:ℂ))*(3)+(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*(1)*(1)+(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*(3)-(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(1)*(1)-(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(1)*(0)*(1)+(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(1)*(1+(v 5:ℂ)+(v 11:ℂ))*(1)+(0)*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(3)-(0)*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*(1)*(1)-(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(3)+(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(1)*(1)+(0)*(1)*(0)*(1)-(0)*(1)*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1)-(1)*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1)+(1)*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)+(1)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1)-(1)*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)-(1)*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*(1)+(1)*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1))))-(((-1:ℂ)^0)*(1+(v 1:ℂ)+(v 12:ℂ))*(((-1:ℂ)^0)*(1+(v 2:ℂ)+(v 10:ℂ))*(((1+(v 3:ℂ)+(v 10:ℂ))*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(3)-(1+(v 3:ℂ)+(v 10:ℂ))*(1+(v 4:ℂ)+(v 11:ℂ))*(1)*(1)-(1+(v 3:ℂ)+(v 10:ℂ))*((v 11:ℂ)*phase (θ 3))*((v 11:ℂ)*phase (-(θ 3)))*(3)+(1+(v 3:ℂ)+(v 10:ℂ))*((v 11:ℂ)*phase (θ 3))*(1)*(1)+(1+(v 3:ℂ)+(v 10:ℂ))*(1)*((v 11:ℂ)*phase (-(θ 3)))*(1)-(1+(v 3:ℂ)+(v 10:ℂ))*(1)*(1+(v 5:ℂ)+(v 11:ℂ))*(1)-(1-(v 8:ℂ)*phase (θ 2))*(1-(v 8:ℂ)*phase (-(θ 2)))*(1+(v 5:ℂ)+(v 11:ℂ))*(3)+(1-(v 8:ℂ)*phase (θ 2))*(1-(v 8:ℂ)*phase (-(θ 2)))*(1)*(1)+(1-(v 8:ℂ)*phase (θ 2))*((v 11:ℂ)*phase (θ 3))*(0)*(3)-(1-(v 8:ℂ)*phase (θ 2))*((v 11:ℂ)*phase (θ 3))*(1)*(1)-(1-(v 8:ℂ)*phase (θ 2))*(1)*(0)*(1)+(1-(v 8:ℂ)*phase (θ 2))*(1)*(1+(v 5:ℂ)+(v 11:ℂ))*(1)+(0)*(1-(v 8:ℂ)*phase (-(θ 2)))*((v 11:ℂ)*phase (-(θ 3)))*(3)-(0)*(1-(v 8:ℂ)*phase (-(θ 2)))*(1)*(1)-(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(3)+(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(1)*(1)+(0)*(1)*(0)*(1)-(0)*(1)*((v 11:ℂ)*phase (-(θ 3)))*(1)-(1)*(1-(v 8:ℂ)*phase (-(θ 2)))*((v 11:ℂ)*phase (-(θ 3)))*(1)+(1)*(1-(v 8:ℂ)*phase (-(θ 2)))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)+(1)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1)-(1)*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)-(1)*((v 11:ℂ)*phase (θ 3))*(0)*(1)+(1)*((v 11:ℂ)*phase (θ 3))*((v 11:ℂ)*phase (-(θ 3)))*(1))))) = _
    simp [starWheelHighRows012346Slice00,Q2,Q3,Q6,starRawGap,starRawSum,starRawEval,starProd,starAngle,Function.update,phase_add,phase_zero,neg_add,neg_neg,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow] <;> push_cast <;> ring
  have R2 : phase (θ 2)*phase (-(θ 2))-1=0 := by rw [phase_unit,sub_self]
  have R3 : phase (θ 3)*phase (-(θ 3))-1=0 := by rw [phase_unit,sub_self]
  have Hc6 : (v 1:ℂ)*(v 2:ℂ)=(v 13:ℂ)+(v 7:ℂ)^2 := by exact_mod_cast h0
  have R6 : (v 1:ℂ)*(v 2:ℂ)-(v 13:ℂ)-(v 7:ℂ)^2=0 := by linear_combination Hc6
  simpa only [R2,R3,R6,mul_zero,add_zero,zero_add] using G
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
def starWheelHighRows012346Slice01 : List StarRawTerm := [⟨1,⟨[0,0,0,0,0,0,10,11],[(1,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,10,11],[(1,1),(3,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,10,11,12],[(1,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,10,11,12],[(1,1),(3,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,10,10,11],[(3,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,10,10,11],[(3,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,10,10,11,12],[(3,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,10,10,11,12],[(3,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,10],[(1,1),(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,10,12],[(1,1),(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,10,11],[(1,1),(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,10,11],[(1,1),(2,1),(3,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,10,11,12],[(1,1),(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,10,11,12],[(1,1),(2,1),(3,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,10,11],[(1,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,10,11,12],[(1,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,8,10],[(1,1),(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,8,10,12],[(1,1),(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,10],[(1,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,10,12],[(1,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,10,11],[(1,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,10,11,12],[(1,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,5,10],[(1,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,5,10,12],[(1,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,10,11],[(1,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,10,11],[(1,1),(3,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,1,10,10,11],[(3,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,1,10,10,11],[(3,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,8,10],[(1,1),(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,8,10,11],[(1,1),(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,1,8,10,11],[(1,1),(2,1),(3,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,5,10,11],[(1,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,5,8,10],[(1,1),(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,4,10],[(1,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,4,10,11],[(1,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,4,5,10],[(1,1) ]⟩⟩]
theorem starWheelHighGap012346Slice01 (v : Fin 16→ℝ) (θ : Fin 6→ℝ)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) :
    starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 0 1-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 0 1 =
      starRawGap (Function.update v 0 1) θ starWheelHighRows012346Slice01 := by
  let Q1 : ℂ := ((-1)*((v 10:ℂ))^2*(1+(v 1:ℂ)+(v 12:ℂ))*((-1)+((-4)*(v 11:ℂ))+((-3)*((v 11:ℂ))^2)+((-2)*(v 4:ℂ))+((-2)*(v 5:ℂ))+((-1)*(v 11:ℂ)*phase (-(θ 3)))+((-1)*(v 11:ℂ)*phase (θ 3))+((-3)*(v 11:ℂ)*(v 4:ℂ))+((-3)*(v 11:ℂ)*(v 5:ℂ))+((-3)*(v 4:ℂ)*(v 5:ℂ))+(3*phase (-(θ 3))*phase (θ 3)*((v 11:ℂ))^2)))
  let Q3 : ℂ := ((v 10:ℂ)*((v 11:ℂ))^2*(phase (θ 1)+((-3)*(v 10:ℂ)))*(1+(v 1:ℂ)+(v 12:ℂ)))
  have G : starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 0 1-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 0 1 = starRawGap (Function.update v 0 1) θ starWheelHighRows012346Slice01+Q1*(phase (θ 1)*phase (-(θ 1))-1)+Q3*(phase (θ 3)*phase (-(θ 3))-1) := by
    change ((-1:ℂ)^0)*(1+(v 1:ℂ)+(v 12:ℂ))*(((-1:ℂ)^1)*((v 10:ℂ)*phase ((0 : Fin 6→ℝ) 1))*((((v 10:ℂ)*phase (-((0 : Fin 6→ℝ) 1)))*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(3)-((v 10:ℂ)*phase (-((0 : Fin 6→ℝ) 1)))*(1+(v 4:ℂ)+(v 11:ℂ))*(1)*(1)-((v 10:ℂ)*phase (-((0 : Fin 6→ℝ) 1)))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(3)+((v 10:ℂ)*phase (-((0 : Fin 6→ℝ) 1)))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(1)*(1)+((v 10:ℂ)*phase (-((0 : Fin 6→ℝ) 1)))*(1)*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1)-((v 10:ℂ)*phase (-((0 : Fin 6→ℝ) 1)))*(1)*(1+(v 5:ℂ)+(v 11:ℂ))*(1)-(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(3)+(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(0)*(1)*(1)+(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*(3)-(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(1)*(1)-(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(1)*(0)*(1)+(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(1)*(1+(v 5:ℂ)+(v 11:ℂ))*(1)+(0)*(0)*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(3)-(0)*(0)*(1)*(1)-(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(3)+(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(1)*(1)+(0)*(1)*(0)*(1)-(0)*(1)*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1)-(1)*(0)*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1)+(1)*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(1)+(1)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1)-(1)*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)-(1)*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*(1)+(1)*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1))))-(((-1:ℂ)^0)*(1+(v 1:ℂ)+(v 12:ℂ))*(((-1:ℂ)^1)*((v 10:ℂ)*phase (θ 1))*((((v 10:ℂ)*phase (-(θ 1)))*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(3)-((v 10:ℂ)*phase (-(θ 1)))*(1+(v 4:ℂ)+(v 11:ℂ))*(1)*(1)-((v 10:ℂ)*phase (-(θ 1)))*((v 11:ℂ)*phase (θ 3))*((v 11:ℂ)*phase (-(θ 3)))*(3)+((v 10:ℂ)*phase (-(θ 1)))*((v 11:ℂ)*phase (θ 3))*(1)*(1)+((v 10:ℂ)*phase (-(θ 1)))*(1)*((v 11:ℂ)*phase (-(θ 3)))*(1)-((v 10:ℂ)*phase (-(θ 1)))*(1)*(1+(v 5:ℂ)+(v 11:ℂ))*(1)-(1-(v 8:ℂ)*phase (θ 2))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(3)+(1-(v 8:ℂ)*phase (θ 2))*(0)*(1)*(1)+(1-(v 8:ℂ)*phase (θ 2))*((v 11:ℂ)*phase (θ 3))*(0)*(3)-(1-(v 8:ℂ)*phase (θ 2))*((v 11:ℂ)*phase (θ 3))*(1)*(1)-(1-(v 8:ℂ)*phase (θ 2))*(1)*(0)*(1)+(1-(v 8:ℂ)*phase (θ 2))*(1)*(1+(v 5:ℂ)+(v 11:ℂ))*(1)+(0)*(0)*((v 11:ℂ)*phase (-(θ 3)))*(3)-(0)*(0)*(1)*(1)-(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(3)+(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(1)*(1)+(0)*(1)*(0)*(1)-(0)*(1)*((v 11:ℂ)*phase (-(θ 3)))*(1)-(1)*(0)*((v 11:ℂ)*phase (-(θ 3)))*(1)+(1)*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(1)+(1)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1)-(1)*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)-(1)*((v 11:ℂ)*phase (θ 3))*(0)*(1)+(1)*((v 11:ℂ)*phase (θ 3))*((v 11:ℂ)*phase (-(θ 3)))*(1))))) = _
    simp [starWheelHighRows012346Slice01,Q1,Q3,starRawGap,starRawSum,starRawEval,starProd,starAngle,Function.update,phase_add,phase_zero,neg_add,neg_neg,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow] <;> push_cast <;> ring
  have R1 : phase (θ 1)*phase (-(θ 1))-1=0 := by rw [phase_unit,sub_self]
  have R3 : phase (θ 3)*phase (-(θ 3))-1=0 := by rw [phase_unit,sub_self]
  simpa only [R1,R3,mul_zero,add_zero,zero_add] using G
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
def starWheelHighRows012346Slice04 : List StarRawTerm := [⟨1,⟨[0,0,0,0,0,0,10,11],[(1,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,10,11],[(1,-1),(3,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,10,11,12],[(1,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,10,11,12],[(1,-1),(3,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8],[(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,12],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,12],[(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,11],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,11],[(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,11,12],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,11,12],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,10],[(1,-1),(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,10,12],[(1,-1),(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,10,11],[(1,-1),(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,10,11],[(1,-1),(2,-1),(3,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,10,11,12],[(1,-1),(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,10,11,12],[(1,-1),(2,-1),(3,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,10,11],[(1,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,10,11,12],[(1,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,5,8],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,5,8],[(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,5,8,12],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,5,8,12],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,8,10],[(1,-1),(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,8,10,12],[(1,-1),(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,10],[(1,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,10,12],[(1,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,10,11],[(1,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,10,11,12],[(1,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,5,10],[(1,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,5,10,12],[(1,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,10,11],[(1,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,10,11],[(1,-1),(3,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,1,8],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,1,8],[(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,1,8,11],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,1,8,11],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,8,10],[(1,-1),(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,8,10,11],[(1,-1),(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,1,8,10,11],[(1,-1),(2,-1),(3,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,5,10,11],[(1,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,1,5,8],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,1,5,8],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,5,8,10],[(1,-1),(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,4,10],[(1,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,4,10,11],[(1,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,1,4,5,10],[(1,-1) ]⟩⟩]
theorem starWheelHighGap012346Slice04 (v : Fin 16→ℝ) (θ : Fin 6→ℝ)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) :
    starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 0 4-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 0 4 =
      starRawGap (Function.update v 0 1) θ starWheelHighRows012346Slice04 := by
  let Q2 : ℂ := ((-1)*((v 8:ℂ))^2*(1+(v 1:ℂ)+(v 12:ℂ))*(1+(v 11:ℂ)+(v 5:ℂ)))
  let Q3 : ℂ := ((-1)*((v 11:ℂ))^2*(1+(v 1:ℂ)+(v 12:ℂ))*(1+(v 10:ℂ)+(v 3:ℂ)+((-1)*(v 10:ℂ)*phase (-(θ 1)))))
  have G : starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 0 4-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 0 4 = starRawGap (Function.update v 0 1) θ starWheelHighRows012346Slice04+Q2*(phase (θ 2)*phase (-(θ 2))-1)+Q3*(phase (θ 3)*phase (-(θ 3))-1) := by
    change ((-1:ℂ)^0)*(1+(v 1:ℂ)+(v 12:ℂ))*(((-1:ℂ)^4)*(1)*((((v 10:ℂ)*phase (-((0 : Fin 6→ℝ) 1)))*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1)-((v 10:ℂ)*phase (-((0 : Fin 6→ℝ) 1)))*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)-((v 10:ℂ)*phase (-((0 : Fin 6→ℝ) 1)))*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1)+((v 10:ℂ)*phase (-((0 : Fin 6→ℝ) 1)))*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)+((v 10:ℂ)*phase (-((0 : Fin 6→ℝ) 1)))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*(1)-((v 10:ℂ)*phase (-((0 : Fin 6→ℝ) 1)))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1)-(1+(v 3:ℂ)+(v 10:ℂ))*(0)*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1)+(1+(v 3:ℂ)+(v 10:ℂ))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(1)+(1+(v 3:ℂ)+(v 10:ℂ))*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1)-(1+(v 3:ℂ)+(v 10:ℂ))*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)-(1+(v 3:ℂ)+(v 10:ℂ))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*(1)+(1+(v 3:ℂ)+(v 10:ℂ))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1)+(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(0)*(0)*(1)-(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(1)-(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*(0)*(1)+(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)+(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*(1)-(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*(1)-(0)*(0)*(0)*(1)+(0)*(0)*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1)+(0)*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*(0)*(1)-(0)*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1)-(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1)+(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1))))-(((-1:ℂ)^0)*(1+(v 1:ℂ)+(v 12:ℂ))*(((-1:ℂ)^4)*(1)*((((v 10:ℂ)*phase (-(θ 1)))*(1-(v 8:ℂ)*phase (-(θ 2)))*((v 11:ℂ)*phase (-(θ 3)))*(1)-((v 10:ℂ)*phase (-(θ 1)))*(1-(v 8:ℂ)*phase (-(θ 2)))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)-((v 10:ℂ)*phase (-(θ 1)))*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1)+((v 10:ℂ)*phase (-(θ 1)))*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)+((v 10:ℂ)*phase (-(θ 1)))*((v 11:ℂ)*phase (θ 3))*(0)*(1)-((v 10:ℂ)*phase (-(θ 1)))*((v 11:ℂ)*phase (θ 3))*((v 11:ℂ)*phase (-(θ 3)))*(1)-(1+(v 3:ℂ)+(v 10:ℂ))*(0)*((v 11:ℂ)*phase (-(θ 3)))*(1)+(1+(v 3:ℂ)+(v 10:ℂ))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(1)+(1+(v 3:ℂ)+(v 10:ℂ))*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1)-(1+(v 3:ℂ)+(v 10:ℂ))*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)-(1+(v 3:ℂ)+(v 10:ℂ))*((v 11:ℂ)*phase (θ 3))*(0)*(1)+(1+(v 3:ℂ)+(v 10:ℂ))*((v 11:ℂ)*phase (θ 3))*((v 11:ℂ)*phase (-(θ 3)))*(1)+(1-(v 8:ℂ)*phase (θ 2))*(0)*(0)*(1)-(1-(v 8:ℂ)*phase (θ 2))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(1)-(1-(v 8:ℂ)*phase (θ 2))*(1-(v 8:ℂ)*phase (-(θ 2)))*(0)*(1)+(1-(v 8:ℂ)*phase (θ 2))*(1-(v 8:ℂ)*phase (-(θ 2)))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)+(1-(v 8:ℂ)*phase (θ 2))*((v 11:ℂ)*phase (θ 3))*(0)*(1)-(1-(v 8:ℂ)*phase (θ 2))*((v 11:ℂ)*phase (θ 3))*(0)*(1)-(0)*(0)*(0)*(1)+(0)*(0)*((v 11:ℂ)*phase (-(θ 3)))*(1)+(0)*(1-(v 8:ℂ)*phase (-(θ 2)))*(0)*(1)-(0)*(1-(v 8:ℂ)*phase (-(θ 2)))*((v 11:ℂ)*phase (-(θ 3)))*(1)-(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1)+(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1))))) = _
    simp [starWheelHighRows012346Slice04,Q2,Q3,starRawGap,starRawSum,starRawEval,starProd,starAngle,Function.update,phase_add,phase_zero,neg_add,neg_neg,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow] <;> push_cast <;> ring
  have R2 : phase (θ 2)*phase (-(θ 2))-1=0 := by rw [phase_unit,sub_self]
  have R3 : phase (θ 3)*phase (-(θ 3))-1=0 := by rw [phase_unit,sub_self]
  simpa only [R2,R3,mul_zero,add_zero,zero_add] using G
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
theorem starWheelHighZero012346Slice02 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 0 2-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 0 2=0 := by
  simp [starWheelSlice6,starWheelSlice5,starWheelHighLocal012346Matrix,Matrix.submatrix_apply,Fin.succAbove,Fin.succ]
theorem starWheelHighZero012346Slice03 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 0 3-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 0 3=0 := by
  simp [starWheelSlice6,starWheelSlice5,starWheelHighLocal012346Matrix,Matrix.submatrix_apply,Fin.succAbove,Fin.succ]
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
def starWheelHighRows012346Row0 : Fin 5→List StarRawTerm := ![starWheelHighRows012346Slice00,starWheelHighRows012346Slice01,[],[],starWheelHighRows012346Slice04]
theorem starWheelHighGap012346Row0 (v : Fin 16→ℝ) (θ : Fin 6→ℝ)
  (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2) (h2 : v 5*v 6=v 15+(v 9)^2) (k : Fin 5) :
  starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 0 k-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 0 k=starRawGap (Function.update v 0 1) θ (starWheelHighRows012346Row0 k) := by
  fin_cases k
  · exact starWheelHighGap012346Slice00 v θ h0 h1 h2
  · exact starWheelHighGap012346Slice01 v θ h0 h1 h2
  · change starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 0 2-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 0 2=starRawGap (Function.update v 0 1) θ []
    simpa [starRawGap,starRawSum] using starWheelHighZero012346Slice02 v θ
  · change starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 0 3-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 0 3=starRawGap (Function.update v 0 1) θ []
    simpa [starRawGap,starRawSum] using starWheelHighZero012346Slice03 v θ
  · exact starWheelHighGap012346Slice04 v θ h0 h1 h2
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
def starWheelHighRows012346Slice10 : List StarRawTerm := [⟨-1,⟨[0,0,0,0,0,0,10,11],[(3,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,10,11],[(3,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8],[(2,1) ]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,8,11],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,11],[(2,-1),(3,-1) ]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,8,11],[(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,11],[(2,1),(3,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,14],[(0,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,14],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,11],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,11],[(0,1) ]⟩⟩,
  ⟨3,⟨[0,0,0,0,0,0,7,11,14],[(0,-1) ]⟩⟩,
  ⟨3,⟨[0,0,0,0,0,0,7,11,14],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,10],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,10],[(0,1) ]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,7,10,11],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,10,11],[(0,-1),(3,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,10,11],[(0,-1),(3,1) ]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,7,10,11],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,10,11],[(0,1),(3,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,10,11],[(0,1),(3,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8],[(0,-1),(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8],[(0,-1),(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8],[(0,1),(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8],[(0,1),(2,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,8,11],[(0,-1),(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,11],[(0,-1),(2,-1),(3,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,8,11],[(0,-1),(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,11],[(0,-1),(2,1),(3,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,8,11],[(0,1),(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,11],[(0,1),(2,-1),(3,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,8,11],[(0,1),(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,11],[(0,1),(2,1),(3,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,7,10,11],[(3,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,7,10,11],[(3,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,7,8],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,7,8],[(2,1) ]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,7,7,8,11],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,7,8,11],[(2,-1),(3,-1) ]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,7,7,8,11],[(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,7,8,11],[(2,1),(3,1) ]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,5,8],[(2,-1) ]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,5,8],[(2,1) ]⟩⟩,
  ⟨3,⟨[0,0,0,0,0,0,5,7,14],[(0,-1) ]⟩⟩,
  ⟨3,⟨[0,0,0,0,0,0,5,7,14],[(0,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,11],[(0,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,11],[(0,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,10],[(0,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,10],[(0,1) ]⟩⟩,
  ⟨3,⟨[0,0,0,0,0,0,5,7,10,11],[(0,-1) ]⟩⟩,
  ⟨3,⟨[0,0,0,0,0,0,5,7,10,11],[(0,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,8],[(0,-1),(2,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,8],[(0,-1),(2,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,8],[(0,1),(2,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,8],[(0,1),(2,1) ]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,5,7,7,8],[(2,-1) ]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,5,7,7,8],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,7],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,7],[(0,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,7,11],[(0,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,7,11],[(0,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,7,10],[(0,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,7,10],[(0,1) ]⟩⟩,
  ⟨3,⟨[0,0,0,0,0,0,4,7,10,11],[(0,-1) ]⟩⟩,
  ⟨3,⟨[0,0,0,0,0,0,4,7,10,11],[(0,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,5,7],[(0,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,5,7],[(0,1) ]⟩⟩,
  ⟨3,⟨[0,0,0,0,0,0,4,5,7,10],[(0,-1) ]⟩⟩,
  ⟨3,⟨[0,0,0,0,0,0,4,5,7,10],[(0,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,3,11],[(3,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,3,11],[(3,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,7],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,7],[(0,1) ]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,3,7,11],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,7,11],[(0,-1),(3,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,7,11],[(0,-1),(3,1) ]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,3,7,11],[(0,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,7,11],[(0,1),(3,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,3,7,11],[(0,1),(3,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,3,7,7,11],[(3,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,3,7,7,11],[(3,1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,5,7],[(0,-1) ]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,5,7],[(0,1) ]⟩⟩,
  ⟨3,⟨[0,0,0,0,0,0,3,5,7,11],[(0,-1) ]⟩⟩,
  ⟨3,⟨[0,0,0,0,0,0,3,5,7,11],[(0,1) ]⟩⟩]
theorem starWheelHighGap012346Slice10 (v : Fin 16→ℝ) (θ : Fin 6→ℝ)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) :
    starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 1 0-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 1 0 =
      starRawGap (Function.update v 0 1) θ starWheelHighRows012346Slice10 := by
  let Q0 : ℂ := (((v 7:ℂ))^2*((v 10:ℂ)+(v 11:ℂ)+(v 3:ℂ)+(v 4:ℂ)+(2*((v 11:ℂ))^2)+((v 8:ℂ)*phase (-(θ 2)))+((v 8:ℂ)*phase (θ 2))+(2*(v 10:ℂ)*(v 4:ℂ))+(2*(v 10:ℂ)*(v 5:ℂ))+(2*(v 11:ℂ)*(v 4:ℂ))+(2*(v 11:ℂ)*(v 5:ℂ))+(2*(v 3:ℂ)*(v 4:ℂ))+(2*(v 3:ℂ)*(v 5:ℂ))+(2*(v 4:ℂ)*(v 5:ℂ))+(3*(v 10:ℂ)*((v 11:ℂ))^2)+(3*(v 3:ℂ)*((v 11:ℂ))^2)+(4*(v 10:ℂ)*(v 11:ℂ))+(4*(v 11:ℂ)*(v 3:ℂ))+((v 10:ℂ)*(v 11:ℂ)*phase (-(θ 3)))+((v 10:ℂ)*(v 11:ℂ)*phase (θ 3))+((v 11:ℂ)*(v 3:ℂ)*phase (-(θ 3)))+((v 11:ℂ)*(v 3:ℂ)*phase (θ 3))+((-2)*phase (-(θ 2))*phase (θ 2)*((v 8:ℂ))^2)+((-2)*phase (-(θ 3))*phase (θ 3)*((v 11:ℂ))^2)+(2*(v 11:ℂ)*(v 8:ℂ)*phase (-(θ 2)))+(2*(v 11:ℂ)*(v 8:ℂ)*phase (θ 2))+(2*(v 5:ℂ)*(v 8:ℂ)*phase (-(θ 2)))+(2*(v 5:ℂ)*(v 8:ℂ)*phase (θ 2))+(3*(v 10:ℂ)*(v 11:ℂ)*(v 4:ℂ))+(3*(v 10:ℂ)*(v 11:ℂ)*(v 5:ℂ))+(3*(v 10:ℂ)*(v 4:ℂ)*(v 5:ℂ))+(3*(v 11:ℂ)*(v 3:ℂ)*(v 4:ℂ))+(3*(v 11:ℂ)*(v 3:ℂ)*(v 5:ℂ))+(3*(v 3:ℂ)*(v 4:ℂ)*(v 5:ℂ))+((v 11:ℂ)*(v 8:ℂ)*phase (-(θ 2))*phase (-(θ 3)))+((v 11:ℂ)*(v 8:ℂ)*phase (θ 2)*phase (θ 3))+((-3)*(v 10:ℂ)*phase (-(θ 3))*phase (θ 3)*((v 11:ℂ))^2)+((-3)*(v 11:ℂ)*phase (-(θ 2))*phase (θ 2)*((v 8:ℂ))^2)+((-3)*(v 3:ℂ)*phase (-(θ 3))*phase (θ 3)*((v 11:ℂ))^2)+((-3)*(v 5:ℂ)*phase (-(θ 2))*phase (θ 2)*((v 8:ℂ))^2)))
  let Q2 : ℂ := (((v 8:ℂ))^2*(2+(3*(v 11:ℂ))+(3*(v 5:ℂ)))*((-1)+((-1)*((v 7:ℂ))^2)+((v 7:ℂ)*phase (-(θ 0)))+((v 7:ℂ)*phase (θ 0))))
  let Q3 : ℂ := (((v 11:ℂ))^2*(2+(3*(v 10:ℂ))+(3*(v 3:ℂ)))*((-1)+((-1)*((v 7:ℂ))^2)+((v 7:ℂ)*phase (-(θ 0)))+((v 7:ℂ)*phase (θ 0))))
  let Q7 : ℂ := ((-1)*(v 7:ℂ)*((-2)+phase (-(θ 0))+phase (θ 0))*(2+(3*(v 11:ℂ))+(3*(v 5:ℂ))))
  have G : starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 1 0-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 1 0 = starRawGap (Function.update v 0 1) θ starWheelHighRows012346Slice10+Q0*(phase (θ 0)*phase (-(θ 0))-1)+Q2*(phase (θ 2)*phase (-(θ 2))-1)+Q3*(phase (θ 3)*phase (-(θ 3))-1)+Q7*((v 3:ℂ)*(v 4:ℂ)-(v 14:ℂ)-(v 8:ℂ)^2) := by
    change ((-1:ℂ)^1)*(1-(v 7:ℂ)*phase ((0 : Fin 6→ℝ) 0))*(((-1:ℂ)^0)*(1-(v 7:ℂ)*phase (-((0 : Fin 6→ℝ) 0)))*(((1+(v 3:ℂ)+(v 10:ℂ))*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(3)-(1+(v 3:ℂ)+(v 10:ℂ))*(1+(v 4:ℂ)+(v 11:ℂ))*(1)*(1)-(1+(v 3:ℂ)+(v 10:ℂ))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(3)+(1+(v 3:ℂ)+(v 10:ℂ))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(1)*(1)+(1+(v 3:ℂ)+(v 10:ℂ))*(1)*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1)-(1+(v 3:ℂ)+(v 10:ℂ))*(1)*(1+(v 5:ℂ)+(v 11:ℂ))*(1)-(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*(1+(v 5:ℂ)+(v 11:ℂ))*(3)+(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*(1)*(1)+(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*(3)-(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(1)*(1)-(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(1)*(0)*(1)+(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(1)*(1+(v 5:ℂ)+(v 11:ℂ))*(1)+(0)*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(3)-(0)*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*(1)*(1)-(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(3)+(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(1)*(1)+(0)*(1)*(0)*(1)-(0)*(1)*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1)-(1)*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1)+(1)*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)+(1)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1)-(1)*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)-(1)*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*(1)+(1)*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1))))-(((-1:ℂ)^1)*(1-(v 7:ℂ)*phase (θ 0))*(((-1:ℂ)^0)*(1-(v 7:ℂ)*phase (-(θ 0)))*(((1+(v 3:ℂ)+(v 10:ℂ))*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(3)-(1+(v 3:ℂ)+(v 10:ℂ))*(1+(v 4:ℂ)+(v 11:ℂ))*(1)*(1)-(1+(v 3:ℂ)+(v 10:ℂ))*((v 11:ℂ)*phase (θ 3))*((v 11:ℂ)*phase (-(θ 3)))*(3)+(1+(v 3:ℂ)+(v 10:ℂ))*((v 11:ℂ)*phase (θ 3))*(1)*(1)+(1+(v 3:ℂ)+(v 10:ℂ))*(1)*((v 11:ℂ)*phase (-(θ 3)))*(1)-(1+(v 3:ℂ)+(v 10:ℂ))*(1)*(1+(v 5:ℂ)+(v 11:ℂ))*(1)-(1-(v 8:ℂ)*phase (θ 2))*(1-(v 8:ℂ)*phase (-(θ 2)))*(1+(v 5:ℂ)+(v 11:ℂ))*(3)+(1-(v 8:ℂ)*phase (θ 2))*(1-(v 8:ℂ)*phase (-(θ 2)))*(1)*(1)+(1-(v 8:ℂ)*phase (θ 2))*((v 11:ℂ)*phase (θ 3))*(0)*(3)-(1-(v 8:ℂ)*phase (θ 2))*((v 11:ℂ)*phase (θ 3))*(1)*(1)-(1-(v 8:ℂ)*phase (θ 2))*(1)*(0)*(1)+(1-(v 8:ℂ)*phase (θ 2))*(1)*(1+(v 5:ℂ)+(v 11:ℂ))*(1)+(0)*(1-(v 8:ℂ)*phase (-(θ 2)))*((v 11:ℂ)*phase (-(θ 3)))*(3)-(0)*(1-(v 8:ℂ)*phase (-(θ 2)))*(1)*(1)-(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(3)+(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(1)*(1)+(0)*(1)*(0)*(1)-(0)*(1)*((v 11:ℂ)*phase (-(θ 3)))*(1)-(1)*(1-(v 8:ℂ)*phase (-(θ 2)))*((v 11:ℂ)*phase (-(θ 3)))*(1)+(1)*(1-(v 8:ℂ)*phase (-(θ 2)))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)+(1)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1)-(1)*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)-(1)*((v 11:ℂ)*phase (θ 3))*(0)*(1)+(1)*((v 11:ℂ)*phase (θ 3))*((v 11:ℂ)*phase (-(θ 3)))*(1))))) = _
    simp [starWheelHighRows012346Slice10,Q0,Q2,Q3,Q7,starRawGap,starRawSum,starRawEval,starProd,starAngle,Function.update,phase_add,phase_zero,neg_add,neg_neg,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow] <;> push_cast <;> ring
  have R0 : phase (θ 0)*phase (-(θ 0))-1=0 := by rw [phase_unit,sub_self]
  have R2 : phase (θ 2)*phase (-(θ 2))-1=0 := by rw [phase_unit,sub_self]
  have R3 : phase (θ 3)*phase (-(θ 3))-1=0 := by rw [phase_unit,sub_self]
  have Hc7 : (v 3:ℂ)*(v 4:ℂ)=(v 14:ℂ)+(v 8:ℂ)^2 := by exact_mod_cast h1
  have R7 : (v 3:ℂ)*(v 4:ℂ)-(v 14:ℂ)-(v 8:ℂ)^2=0 := by linear_combination Hc7
  simpa only [R0,R2,R3,R7,mul_zero,add_zero,zero_add] using G
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
def starWheelHighRows012346Slice11 : List StarRawTerm := [⟨-1,⟨[0,0,0,0,0,0,10,11],[(1,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,10,11],[(1,1),(3,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,10],[(1,1),(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,10,11],[(1,1),(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,10,11],[(1,1),(2,1),(3,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,10,11],[(0,1),(1,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,10,11],[(0,1),(1,1),(3,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,10],[(0,1),(1,1),(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,10,11],[(0,1),(1,1),(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,8,10,11],[(0,1),(1,1),(2,1),(3,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,5,10,11],[(1,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,5,8,10],[(1,1),(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,7,10,11],[(0,1),(1,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,7,8,10],[(0,1),(1,1),(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,4,10],[(1,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,4,10,11],[(1,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,7,10],[(0,1),(1,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,7,10,11],[(0,1),(1,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,4,5,10],[(1,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,5,7,10],[(0,1),(1,1) ]⟩⟩]
theorem starWheelHighGap012346Slice11 (v : Fin 16→ℝ) (θ : Fin 6→ℝ)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) :
    starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 1 1-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 1 1 =
      starRawGap (Function.update v 0 1) θ starWheelHighRows012346Slice11 := by
  let Q3 : ℂ := ((v 10:ℂ)*phase (θ 1)*((v 11:ℂ))^2*((-1)+((v 7:ℂ)*phase (θ 0))))
  have G : starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 1 1-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 1 1 = starRawGap (Function.update v 0 1) θ starWheelHighRows012346Slice11+Q3*(phase (θ 3)*phase (-(θ 3))-1) := by
    change ((-1:ℂ)^1)*(1-(v 7:ℂ)*phase ((0 : Fin 6→ℝ) 0))*(((-1:ℂ)^1)*((v 10:ℂ)*phase ((0 : Fin 6→ℝ) 1))*(((0)*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(3)-(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(1)*(1)-(0)*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(3)+(0)*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(1)*(1)+(0)*(1)*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1)-(0)*(1)*(1+(v 5:ℂ)+(v 11:ℂ))*(1)-(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(3)+(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(0)*(1)*(1)+(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*(3)-(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(1)*(1)-(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(1)*(0)*(1)+(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(1)*(1+(v 5:ℂ)+(v 11:ℂ))*(1)+(0)*(0)*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(3)-(0)*(0)*(1)*(1)-(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(3)+(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(1)*(1)+(0)*(1)*(0)*(1)-(0)*(1)*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1)-(1)*(0)*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1)+(1)*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(1)+(1)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1)-(1)*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)-(1)*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*(1)+(1)*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1))))-(((-1:ℂ)^1)*(1-(v 7:ℂ)*phase (θ 0))*(((-1:ℂ)^1)*((v 10:ℂ)*phase (θ 1))*(((0)*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(3)-(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(1)*(1)-(0)*((v 11:ℂ)*phase (θ 3))*((v 11:ℂ)*phase (-(θ 3)))*(3)+(0)*((v 11:ℂ)*phase (θ 3))*(1)*(1)+(0)*(1)*((v 11:ℂ)*phase (-(θ 3)))*(1)-(0)*(1)*(1+(v 5:ℂ)+(v 11:ℂ))*(1)-(1-(v 8:ℂ)*phase (θ 2))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(3)+(1-(v 8:ℂ)*phase (θ 2))*(0)*(1)*(1)+(1-(v 8:ℂ)*phase (θ 2))*((v 11:ℂ)*phase (θ 3))*(0)*(3)-(1-(v 8:ℂ)*phase (θ 2))*((v 11:ℂ)*phase (θ 3))*(1)*(1)-(1-(v 8:ℂ)*phase (θ 2))*(1)*(0)*(1)+(1-(v 8:ℂ)*phase (θ 2))*(1)*(1+(v 5:ℂ)+(v 11:ℂ))*(1)+(0)*(0)*((v 11:ℂ)*phase (-(θ 3)))*(3)-(0)*(0)*(1)*(1)-(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(3)+(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(1)*(1)+(0)*(1)*(0)*(1)-(0)*(1)*((v 11:ℂ)*phase (-(θ 3)))*(1)-(1)*(0)*((v 11:ℂ)*phase (-(θ 3)))*(1)+(1)*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(1)+(1)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1)-(1)*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)-(1)*((v 11:ℂ)*phase (θ 3))*(0)*(1)+(1)*((v 11:ℂ)*phase (θ 3))*((v 11:ℂ)*phase (-(θ 3)))*(1))))) = _
    simp [starWheelHighRows012346Slice11,Q3,starRawGap,starRawSum,starRawEval,starProd,starAngle,Function.update,phase_add,phase_zero,neg_add,neg_neg,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow] <;> push_cast <;> ring
  have R3 : phase (θ 3)*phase (-(θ 3))-1=0 := by rw [phase_unit,sub_self]
  simpa only [R3,mul_zero,add_zero,zero_add] using G
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
def starWheelHighRows012346Slice14 : List StarRawTerm := [⟨1,⟨[0,0,0,0,0,0,8],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,11],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,11],[(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,14],[(0,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,11],[(0,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,11,14],[(0,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,10],[(0,1) ]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,7,10,11],[(0,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,8],[(0,1),(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,8],[(0,1),(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,8,11],[(0,1),(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,8,11],[(0,1),(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,8],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,8],[(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,5,7,14],[(0,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,5,7,11],[(0,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,5,7,10],[(0,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,5,7,10,11],[(0,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,5,7,8],[(0,1),(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,5,7,8],[(0,1),(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,4,7],[(0,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,4,7,11],[(0,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,4,7,10],[(0,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,4,7,10,11],[(0,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,4,5,7],[(0,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,4,5,7,10],[(0,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,3,7],[(0,1) ]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,3,7,11],[(0,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,3,5,7],[(0,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,3,5,7,11],[(0,1) ]⟩⟩]
theorem starWheelHighGap012346Slice14 (v : Fin 16→ℝ) (θ : Fin 6→ℝ)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) :
    starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 1 4-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 1 4 =
      starRawGap (Function.update v 0 1) θ starWheelHighRows012346Slice14 := by
  let Q2 : ℂ := ((-1)*((v 8:ℂ))^2*((-1)+((v 7:ℂ)*phase (θ 0)))*(1+(v 11:ℂ)+(v 5:ℂ)))
  let Q3 : ℂ := ((-1)*((v 11:ℂ))^2*((-1)+((v 7:ℂ)*phase (θ 0)))*(1+(v 10:ℂ)+(v 3:ℂ)))
  let Q7 : ℂ := ((v 7:ℂ)*((-1)+phase (θ 0))*(1+(v 11:ℂ)+(v 5:ℂ)))
  have G : starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 1 4-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 1 4 = starRawGap (Function.update v 0 1) θ starWheelHighRows012346Slice14+Q2*(phase (θ 2)*phase (-(θ 2))-1)+Q3*(phase (θ 3)*phase (-(θ 3))-1)+Q7*((v 3:ℂ)*(v 4:ℂ)-(v 14:ℂ)-(v 8:ℂ)^2) := by
    change ((-1:ℂ)^1)*(1-(v 7:ℂ)*phase ((0 : Fin 6→ℝ) 0))*(((-1:ℂ)^4)*(1)*(((0)*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1)-(0)*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)-(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1)+(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)+(0)*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*(1)-(0)*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1)-(1+(v 3:ℂ)+(v 10:ℂ))*(0)*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1)+(1+(v 3:ℂ)+(v 10:ℂ))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(1)+(1+(v 3:ℂ)+(v 10:ℂ))*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1)-(1+(v 3:ℂ)+(v 10:ℂ))*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)-(1+(v 3:ℂ)+(v 10:ℂ))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*(1)+(1+(v 3:ℂ)+(v 10:ℂ))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1)+(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(0)*(0)*(1)-(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(1)-(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*(0)*(1)+(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)+(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*(1)-(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*(1)-(0)*(0)*(0)*(1)+(0)*(0)*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1)+(0)*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*(0)*(1)-(0)*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1)-(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1)+(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1))))-(((-1:ℂ)^1)*(1-(v 7:ℂ)*phase (θ 0))*(((-1:ℂ)^4)*(1)*(((0)*(1-(v 8:ℂ)*phase (-(θ 2)))*((v 11:ℂ)*phase (-(θ 3)))*(1)-(0)*(1-(v 8:ℂ)*phase (-(θ 2)))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)-(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1)+(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)+(0)*((v 11:ℂ)*phase (θ 3))*(0)*(1)-(0)*((v 11:ℂ)*phase (θ 3))*((v 11:ℂ)*phase (-(θ 3)))*(1)-(1+(v 3:ℂ)+(v 10:ℂ))*(0)*((v 11:ℂ)*phase (-(θ 3)))*(1)+(1+(v 3:ℂ)+(v 10:ℂ))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(1)+(1+(v 3:ℂ)+(v 10:ℂ))*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1)-(1+(v 3:ℂ)+(v 10:ℂ))*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)-(1+(v 3:ℂ)+(v 10:ℂ))*((v 11:ℂ)*phase (θ 3))*(0)*(1)+(1+(v 3:ℂ)+(v 10:ℂ))*((v 11:ℂ)*phase (θ 3))*((v 11:ℂ)*phase (-(θ 3)))*(1)+(1-(v 8:ℂ)*phase (θ 2))*(0)*(0)*(1)-(1-(v 8:ℂ)*phase (θ 2))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(1)-(1-(v 8:ℂ)*phase (θ 2))*(1-(v 8:ℂ)*phase (-(θ 2)))*(0)*(1)+(1-(v 8:ℂ)*phase (θ 2))*(1-(v 8:ℂ)*phase (-(θ 2)))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)+(1-(v 8:ℂ)*phase (θ 2))*((v 11:ℂ)*phase (θ 3))*(0)*(1)-(1-(v 8:ℂ)*phase (θ 2))*((v 11:ℂ)*phase (θ 3))*(0)*(1)-(0)*(0)*(0)*(1)+(0)*(0)*((v 11:ℂ)*phase (-(θ 3)))*(1)+(0)*(1-(v 8:ℂ)*phase (-(θ 2)))*(0)*(1)-(0)*(1-(v 8:ℂ)*phase (-(θ 2)))*((v 11:ℂ)*phase (-(θ 3)))*(1)-(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1)+(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1))))) = _
    simp [starWheelHighRows012346Slice14,Q2,Q3,Q7,starRawGap,starRawSum,starRawEval,starProd,starAngle,Function.update,phase_add,phase_zero,neg_add,neg_neg,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow] <;> push_cast <;> ring
  have R2 : phase (θ 2)*phase (-(θ 2))-1=0 := by rw [phase_unit,sub_self]
  have R3 : phase (θ 3)*phase (-(θ 3))-1=0 := by rw [phase_unit,sub_self]
  have Hc7 : (v 3:ℂ)*(v 4:ℂ)=(v 14:ℂ)+(v 8:ℂ)^2 := by exact_mod_cast h1
  have R7 : (v 3:ℂ)*(v 4:ℂ)-(v 14:ℂ)-(v 8:ℂ)^2=0 := by linear_combination Hc7
  simpa only [R2,R3,R7,mul_zero,add_zero,zero_add] using G
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
theorem starWheelHighZero012346Slice12 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 1 2-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 1 2=0 := by
  simp [starWheelSlice6,starWheelSlice5,starWheelHighLocal012346Matrix,Matrix.submatrix_apply,Fin.succAbove,Fin.succ]
theorem starWheelHighZero012346Slice13 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 1 3-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 1 3=0 := by
  simp [starWheelSlice6,starWheelSlice5,starWheelHighLocal012346Matrix,Matrix.submatrix_apply,Fin.succAbove,Fin.succ]
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
def starWheelHighRows012346Row1 : Fin 5→List StarRawTerm := ![starWheelHighRows012346Slice10,starWheelHighRows012346Slice11,[],[],starWheelHighRows012346Slice14]
theorem starWheelHighGap012346Row1 (v : Fin 16→ℝ) (θ : Fin 6→ℝ)
  (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2) (h2 : v 5*v 6=v 15+(v 9)^2) (k : Fin 5) :
  starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 1 k-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 1 k=starRawGap (Function.update v 0 1) θ (starWheelHighRows012346Row1 k) := by
  fin_cases k
  · exact starWheelHighGap012346Slice10 v θ h0 h1 h2
  · exact starWheelHighGap012346Slice11 v θ h0 h1 h2
  · change starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 1 2-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 1 2=starRawGap (Function.update v 0 1) θ []
    simpa [starRawGap,starRawSum] using starWheelHighZero012346Slice12 v θ
  · change starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 1 3-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 1 3=starRawGap (Function.update v 0 1) θ []
    simpa [starRawGap,starRawSum] using starWheelHighZero012346Slice13 v θ
  · exact starWheelHighGap012346Slice14 v θ h0 h1 h2
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
theorem starWheelHighZero012346Slice20 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 2 0-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 2 0=0 := by
  simp [starWheelSlice6,starWheelSlice5,starWheelHighLocal012346Matrix,Matrix.submatrix_apply,Fin.succAbove,Fin.succ]
theorem starWheelHighZero012346Slice21 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 2 1-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 2 1=0 := by
  simp [starWheelSlice6,starWheelSlice5,starWheelHighLocal012346Matrix,Matrix.submatrix_apply,Fin.succAbove,Fin.succ]
theorem starWheelHighZero012346Slice22 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 2 2-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 2 2=0 := by
  simp [starWheelSlice6,starWheelSlice5,starWheelHighLocal012346Matrix,Matrix.submatrix_apply,Fin.succAbove,Fin.succ]
theorem starWheelHighZero012346Slice23 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 2 3-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 2 3=0 := by
  simp [starWheelSlice6,starWheelSlice5,starWheelHighLocal012346Matrix,Matrix.submatrix_apply,Fin.succAbove,Fin.succ]
theorem starWheelHighZero012346Slice24 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 2 4-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 2 4=0 := by
  simp [starWheelSlice6,starWheelSlice5,starWheelHighLocal012346Matrix,Matrix.submatrix_apply,Fin.succAbove,Fin.succ]
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
def starWheelHighRows012346Row2 : Fin 5→List StarRawTerm := ![[],[],[],[],[]]
theorem starWheelHighGap012346Row2 (v : Fin 16→ℝ) (θ : Fin 6→ℝ)
  (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2) (h2 : v 5*v 6=v 15+(v 9)^2) (k : Fin 5) :
  starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 2 k-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 2 k=starRawGap (Function.update v 0 1) θ (starWheelHighRows012346Row2 k) := by
  fin_cases k
  · change starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 2 0-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 2 0=starRawGap (Function.update v 0 1) θ []
    simpa [starRawGap,starRawSum] using starWheelHighZero012346Slice20 v θ
  · change starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 2 1-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 2 1=starRawGap (Function.update v 0 1) θ []
    simpa [starRawGap,starRawSum] using starWheelHighZero012346Slice21 v θ
  · change starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 2 2-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 2 2=starRawGap (Function.update v 0 1) θ []
    simpa [starRawGap,starRawSum] using starWheelHighZero012346Slice22 v θ
  · change starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 2 3-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 2 3=starRawGap (Function.update v 0 1) θ []
    simpa [starRawGap,starRawSum] using starWheelHighZero012346Slice23 v θ
  · change starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 2 4-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 2 4=starRawGap (Function.update v 0 1) θ []
    simpa [starRawGap,starRawSum] using starWheelHighZero012346Slice24 v θ
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
theorem starWheelHighZero012346Slice30 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 3 0-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 3 0=0 := by
  simp [starWheelSlice6,starWheelSlice5,starWheelHighLocal012346Matrix,Matrix.submatrix_apply,Fin.succAbove,Fin.succ]
theorem starWheelHighZero012346Slice31 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 3 1-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 3 1=0 := by
  simp [starWheelSlice6,starWheelSlice5,starWheelHighLocal012346Matrix,Matrix.submatrix_apply,Fin.succAbove,Fin.succ]
theorem starWheelHighZero012346Slice32 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 3 2-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 3 2=0 := by
  simp [starWheelSlice6,starWheelSlice5,starWheelHighLocal012346Matrix,Matrix.submatrix_apply,Fin.succAbove,Fin.succ]
theorem starWheelHighZero012346Slice33 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 3 3-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 3 3=0 := by
  simp [starWheelSlice6,starWheelSlice5,starWheelHighLocal012346Matrix,Matrix.submatrix_apply,Fin.succAbove,Fin.succ]
theorem starWheelHighZero012346Slice34 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 3 4-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 3 4=0 := by
  simp [starWheelSlice6,starWheelSlice5,starWheelHighLocal012346Matrix,Matrix.submatrix_apply,Fin.succAbove,Fin.succ]
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
def starWheelHighRows012346Row3 : Fin 5→List StarRawTerm := ![[],[],[],[],[]]
theorem starWheelHighGap012346Row3 (v : Fin 16→ℝ) (θ : Fin 6→ℝ)
  (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2) (h2 : v 5*v 6=v 15+(v 9)^2) (k : Fin 5) :
  starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 3 k-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 3 k=starRawGap (Function.update v 0 1) θ (starWheelHighRows012346Row3 k) := by
  fin_cases k
  · change starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 3 0-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 3 0=starRawGap (Function.update v 0 1) θ []
    simpa [starRawGap,starRawSum] using starWheelHighZero012346Slice30 v θ
  · change starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 3 1-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 3 1=starRawGap (Function.update v 0 1) θ []
    simpa [starRawGap,starRawSum] using starWheelHighZero012346Slice31 v θ
  · change starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 3 2-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 3 2=starRawGap (Function.update v 0 1) θ []
    simpa [starRawGap,starRawSum] using starWheelHighZero012346Slice32 v θ
  · change starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 3 3-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 3 3=starRawGap (Function.update v 0 1) θ []
    simpa [starRawGap,starRawSum] using starWheelHighZero012346Slice33 v θ
  · change starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 3 4-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 3 4=starRawGap (Function.update v 0 1) θ []
    simpa [starRawGap,starRawSum] using starWheelHighZero012346Slice34 v θ
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
theorem starWheelHighZero012346Slice40 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 4 0-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 4 0=0 := by
  simp [starWheelSlice6,starWheelSlice5,starWheelHighLocal012346Matrix,Matrix.submatrix_apply,Fin.succAbove,Fin.succ]
theorem starWheelHighZero012346Slice41 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 4 1-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 4 1=0 := by
  simp [starWheelSlice6,starWheelSlice5,starWheelHighLocal012346Matrix,Matrix.submatrix_apply,Fin.succAbove,Fin.succ]
theorem starWheelHighZero012346Slice42 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 4 2-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 4 2=0 := by
  simp [starWheelSlice6,starWheelSlice5,starWheelHighLocal012346Matrix,Matrix.submatrix_apply,Fin.succAbove,Fin.succ]
theorem starWheelHighZero012346Slice43 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 4 3-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 4 3=0 := by
  simp [starWheelSlice6,starWheelSlice5,starWheelHighLocal012346Matrix,Matrix.submatrix_apply,Fin.succAbove,Fin.succ]
theorem starWheelHighZero012346Slice44 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 4 4-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 4 4=0 := by
  simp [starWheelSlice6,starWheelSlice5,starWheelHighLocal012346Matrix,Matrix.submatrix_apply,Fin.succAbove,Fin.succ]
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
def starWheelHighRows012346Row4 : Fin 5→List StarRawTerm := ![[],[],[],[],[]]
theorem starWheelHighGap012346Row4 (v : Fin 16→ℝ) (θ : Fin 6→ℝ)
  (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2) (h2 : v 5*v 6=v 15+(v 9)^2) (k : Fin 5) :
  starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 4 k-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 4 k=starRawGap (Function.update v 0 1) θ (starWheelHighRows012346Row4 k) := by
  fin_cases k
  · change starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 4 0-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 4 0=starRawGap (Function.update v 0 1) θ []
    simpa [starRawGap,starRawSum] using starWheelHighZero012346Slice40 v θ
  · change starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 4 1-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 4 1=starRawGap (Function.update v 0 1) θ []
    simpa [starRawGap,starRawSum] using starWheelHighZero012346Slice41 v θ
  · change starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 4 2-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 4 2=starRawGap (Function.update v 0 1) θ []
    simpa [starRawGap,starRawSum] using starWheelHighZero012346Slice42 v θ
  · change starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 4 3-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 4 3=starRawGap (Function.update v 0 1) θ []
    simpa [starRawGap,starRawSum] using starWheelHighZero012346Slice43 v θ
  · change starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 4 4-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 4 4=starRawGap (Function.update v 0 1) θ []
    simpa [starRawGap,starRawSum] using starWheelHighZero012346Slice44 v θ
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
def starWheelHighRows012346Slice50 : List StarRawTerm := [⟨-1,⟨[0,0,0,0,0,0,10,11],[(1,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,10,11],[(1,-1),(3,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8],[(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,11],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,11],[(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,10],[(1,-1),(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,10,11],[(1,-1),(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,8,10,11],[(1,-1),(2,-1),(3,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,14],[(0,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,11],[(0,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,11,14],[(0,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,10],[(0,-1) ]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,7,10,11],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,10,11],[(0,-1),(1,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,10,11],[(0,-1),(1,-1),(3,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,8],[(0,-1),(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,8],[(0,-1),(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,8,11],[(0,-1),(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,8,11],[(0,-1),(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,10],[(0,-1),(1,-1),(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,7,8,10,11],[(0,-1),(1,-1),(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,7,8,10,11],[(0,-1),(1,-1),(2,-1),(3,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,5,10,11],[(1,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,8],[(2,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,8],[(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,5,8,10],[(1,-1),(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,5,7,14],[(0,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,5,7,11],[(0,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,5,7,10],[(0,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,5,7,10,11],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,7,10,11],[(0,-1),(1,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,5,7,8],[(0,-1),(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,5,7,8],[(0,-1),(2,1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,5,7,8,10],[(0,-1),(1,-1),(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,4,10],[(1,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,4,10,11],[(1,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,4,7],[(0,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,4,7,11],[(0,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,4,7,10],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,7,10],[(0,-1),(1,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,4,7,10,11],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,7,10,11],[(0,-1),(1,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,4,5,10],[(1,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,4,5,7],[(0,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,4,5,7,10],[(0,-1) ]⟩⟩,
  ⟨1,⟨[0,0,0,0,0,0,4,5,7,10],[(0,-1),(1,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,3,7],[(0,-1) ]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,3,7,11],[(0,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,3,5,7],[(0,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,3,5,7,11],[(0,-1) ]⟩⟩]
theorem starWheelHighGap012346Slice50 (v : Fin 16→ℝ) (θ : Fin 6→ℝ)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) :
    starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 5 0-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 5 0 =
      starRawGap (Function.update v 0 1) θ starWheelHighRows012346Slice50 := by
  let Q2 : ℂ := ((-1)*((v 8:ℂ))^2*((-1)+((v 7:ℂ)*phase (-(θ 0))))*(1+(v 11:ℂ)+(v 5:ℂ)))
  let Q3 : ℂ := ((-1)*((v 11:ℂ))^2*((-1)+((v 7:ℂ)*phase (-(θ 0))))*(1+(v 10:ℂ)+(v 3:ℂ)+((-1)*(v 10:ℂ)*phase (-(θ 1)))))
  let Q7 : ℂ := ((v 7:ℂ)*((-1)+phase (-(θ 0)))*(1+(v 11:ℂ)+(v 5:ℂ)))
  have G : starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 5 0-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 5 0 = starRawGap (Function.update v 0 1) θ starWheelHighRows012346Slice50+Q2*(phase (θ 2)*phase (-(θ 2))-1)+Q3*(phase (θ 3)*phase (-(θ 3))-1)+Q7*((v 3:ℂ)*(v 4:ℂ)-(v 14:ℂ)-(v 8:ℂ)^2) := by
    change ((-1:ℂ)^5)*(1)*(((-1:ℂ)^0)*(1-(v 7:ℂ)*phase (-((0 : Fin 6→ℝ) 0)))*((((v 10:ℂ)*phase (-((0 : Fin 6→ℝ) 1)))*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1)-((v 10:ℂ)*phase (-((0 : Fin 6→ℝ) 1)))*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)-((v 10:ℂ)*phase (-((0 : Fin 6→ℝ) 1)))*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1)+((v 10:ℂ)*phase (-((0 : Fin 6→ℝ) 1)))*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)+((v 10:ℂ)*phase (-((0 : Fin 6→ℝ) 1)))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*(1)-((v 10:ℂ)*phase (-((0 : Fin 6→ℝ) 1)))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1)-(1+(v 3:ℂ)+(v 10:ℂ))*(0)*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1)+(1+(v 3:ℂ)+(v 10:ℂ))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(1)+(1+(v 3:ℂ)+(v 10:ℂ))*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1)-(1+(v 3:ℂ)+(v 10:ℂ))*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)-(1+(v 3:ℂ)+(v 10:ℂ))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*(1)+(1+(v 3:ℂ)+(v 10:ℂ))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1)+(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(0)*(0)*(1)-(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(1)-(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*(0)*(1)+(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)+(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*(1)-(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*(1)-(0)*(0)*(0)*(1)+(0)*(0)*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1)+(0)*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*(0)*(1)-(0)*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1)-(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1)+(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1))))-(((-1:ℂ)^5)*(1)*(((-1:ℂ)^0)*(1-(v 7:ℂ)*phase (-(θ 0)))*((((v 10:ℂ)*phase (-(θ 1)))*(1-(v 8:ℂ)*phase (-(θ 2)))*((v 11:ℂ)*phase (-(θ 3)))*(1)-((v 10:ℂ)*phase (-(θ 1)))*(1-(v 8:ℂ)*phase (-(θ 2)))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)-((v 10:ℂ)*phase (-(θ 1)))*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1)+((v 10:ℂ)*phase (-(θ 1)))*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)+((v 10:ℂ)*phase (-(θ 1)))*((v 11:ℂ)*phase (θ 3))*(0)*(1)-((v 10:ℂ)*phase (-(θ 1)))*((v 11:ℂ)*phase (θ 3))*((v 11:ℂ)*phase (-(θ 3)))*(1)-(1+(v 3:ℂ)+(v 10:ℂ))*(0)*((v 11:ℂ)*phase (-(θ 3)))*(1)+(1+(v 3:ℂ)+(v 10:ℂ))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(1)+(1+(v 3:ℂ)+(v 10:ℂ))*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1)-(1+(v 3:ℂ)+(v 10:ℂ))*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)-(1+(v 3:ℂ)+(v 10:ℂ))*((v 11:ℂ)*phase (θ 3))*(0)*(1)+(1+(v 3:ℂ)+(v 10:ℂ))*((v 11:ℂ)*phase (θ 3))*((v 11:ℂ)*phase (-(θ 3)))*(1)+(1-(v 8:ℂ)*phase (θ 2))*(0)*(0)*(1)-(1-(v 8:ℂ)*phase (θ 2))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(1)-(1-(v 8:ℂ)*phase (θ 2))*(1-(v 8:ℂ)*phase (-(θ 2)))*(0)*(1)+(1-(v 8:ℂ)*phase (θ 2))*(1-(v 8:ℂ)*phase (-(θ 2)))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)+(1-(v 8:ℂ)*phase (θ 2))*((v 11:ℂ)*phase (θ 3))*(0)*(1)-(1-(v 8:ℂ)*phase (θ 2))*((v 11:ℂ)*phase (θ 3))*(0)*(1)-(0)*(0)*(0)*(1)+(0)*(0)*((v 11:ℂ)*phase (-(θ 3)))*(1)+(0)*(1-(v 8:ℂ)*phase (-(θ 2)))*(0)*(1)-(0)*(1-(v 8:ℂ)*phase (-(θ 2)))*((v 11:ℂ)*phase (-(θ 3)))*(1)-(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1)+(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1))))) = _
    simp [starWheelHighRows012346Slice50,Q2,Q3,Q7,starRawGap,starRawSum,starRawEval,starProd,starAngle,Function.update,phase_add,phase_zero,neg_add,neg_neg,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow] <;> push_cast <;> ring
  have R2 : phase (θ 2)*phase (-(θ 2))-1=0 := by rw [phase_unit,sub_self]
  have R3 : phase (θ 3)*phase (-(θ 3))-1=0 := by rw [phase_unit,sub_self]
  have Hc7 : (v 3:ℂ)*(v 4:ℂ)=(v 14:ℂ)+(v 8:ℂ)^2 := by exact_mod_cast h1
  have R7 : (v 3:ℂ)*(v 4:ℂ)-(v 14:ℂ)-(v 8:ℂ)^2=0 := by linear_combination Hc7
  simpa only [R2,R3,R7,mul_zero,add_zero,zero_add] using G
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
def starWheelHighRows012346Slice51 : List StarRawTerm := [⟨-1,⟨[0,0,0,0,0,0,8],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8],[(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,11],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,11],[(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,10],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,10],[(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,10,11],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,8,10,11],[(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,5,8],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,5,8],[(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,5,8,10],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,5,8,10],[(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,2,8],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,2,8],[(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,2,8,11],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,2,8,11],[(2,1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,2,5,8],[(2,-1) ]⟩⟩,
  ⟨-1,⟨[0,0,0,0,0,0,2,5,8],[(2,1) ]⟩⟩]
theorem starWheelHighGap012346Slice51 (v : Fin 16→ℝ) (θ : Fin 6→ℝ)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) :
    starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 5 1-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 5 1 =
      starRawGap (Function.update v 0 1) θ starWheelHighRows012346Slice51 := by
  let Q2 : ℂ := ((-1)*((v 8:ℂ))^2*(1+(v 10:ℂ)+(v 2:ℂ))*(1+(v 11:ℂ)+(v 5:ℂ)))
  let Q3 : ℂ := ((-1)*((v 11:ℂ))^2*(1+(v 10:ℂ)+(v 2:ℂ))*(1+(v 10:ℂ)+(v 3:ℂ)))
  have G : starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 5 1-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 5 1 = starRawGap (Function.update v 0 1) θ starWheelHighRows012346Slice51+Q2*(phase (θ 2)*phase (-(θ 2))-1)+Q3*(phase (θ 3)*phase (-(θ 3))-1) := by
    change ((-1:ℂ)^5)*(1)*(((-1:ℂ)^1)*(1+(v 2:ℂ)+(v 10:ℂ))*(((0)*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1)-(0)*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)-(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1)+(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)+(0)*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*(1)-(0)*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1)-(1+(v 3:ℂ)+(v 10:ℂ))*(0)*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1)+(1+(v 3:ℂ)+(v 10:ℂ))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(1)+(1+(v 3:ℂ)+(v 10:ℂ))*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1)-(1+(v 3:ℂ)+(v 10:ℂ))*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)-(1+(v 3:ℂ)+(v 10:ℂ))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*(1)+(1+(v 3:ℂ)+(v 10:ℂ))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1)+(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(0)*(0)*(1)-(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(1)-(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*(0)*(1)+(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)+(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*(1)-(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*(1)-(0)*(0)*(0)*(1)+(0)*(0)*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1)+(0)*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*(0)*(1)-(0)*(1-(v 8:ℂ)*phase (-((0 : Fin 6→ℝ) 2)))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1)-(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1)+(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1))))-(((-1:ℂ)^5)*(1)*(((-1:ℂ)^1)*(1+(v 2:ℂ)+(v 10:ℂ))*(((0)*(1-(v 8:ℂ)*phase (-(θ 2)))*((v 11:ℂ)*phase (-(θ 3)))*(1)-(0)*(1-(v 8:ℂ)*phase (-(θ 2)))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)-(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1)+(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)+(0)*((v 11:ℂ)*phase (θ 3))*(0)*(1)-(0)*((v 11:ℂ)*phase (θ 3))*((v 11:ℂ)*phase (-(θ 3)))*(1)-(1+(v 3:ℂ)+(v 10:ℂ))*(0)*((v 11:ℂ)*phase (-(θ 3)))*(1)+(1+(v 3:ℂ)+(v 10:ℂ))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(1)+(1+(v 3:ℂ)+(v 10:ℂ))*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1)-(1+(v 3:ℂ)+(v 10:ℂ))*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)-(1+(v 3:ℂ)+(v 10:ℂ))*((v 11:ℂ)*phase (θ 3))*(0)*(1)+(1+(v 3:ℂ)+(v 10:ℂ))*((v 11:ℂ)*phase (θ 3))*((v 11:ℂ)*phase (-(θ 3)))*(1)+(1-(v 8:ℂ)*phase (θ 2))*(0)*(0)*(1)-(1-(v 8:ℂ)*phase (θ 2))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(1)-(1-(v 8:ℂ)*phase (θ 2))*(1-(v 8:ℂ)*phase (-(θ 2)))*(0)*(1)+(1-(v 8:ℂ)*phase (θ 2))*(1-(v 8:ℂ)*phase (-(θ 2)))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)+(1-(v 8:ℂ)*phase (θ 2))*((v 11:ℂ)*phase (θ 3))*(0)*(1)-(1-(v 8:ℂ)*phase (θ 2))*((v 11:ℂ)*phase (θ 3))*(0)*(1)-(0)*(0)*(0)*(1)+(0)*(0)*((v 11:ℂ)*phase (-(θ 3)))*(1)+(0)*(1-(v 8:ℂ)*phase (-(θ 2)))*(0)*(1)-(0)*(1-(v 8:ℂ)*phase (-(θ 2)))*((v 11:ℂ)*phase (-(θ 3)))*(1)-(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1)+(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1))))) = _
    simp [starWheelHighRows012346Slice51,Q2,Q3,starRawGap,starRawSum,starRawEval,starProd,starAngle,Function.update,phase_add,phase_zero,neg_add,neg_neg,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow] <;> push_cast <;> ring
  have R2 : phase (θ 2)*phase (-(θ 2))-1=0 := by rw [phase_unit,sub_self]
  have R3 : phase (θ 3)*phase (-(θ 3))-1=0 := by rw [phase_unit,sub_self]
  simpa only [R2,R3,mul_zero,add_zero,zero_add] using G
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
def starWheelHighRows012346Slice52 : List StarRawTerm := []
theorem starWheelHighGap012346Slice52 (v : Fin 16→ℝ) (θ : Fin 6→ℝ)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) :
    starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 5 2-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 5 2 =
      starRawGap (Function.update v 0 1) θ starWheelHighRows012346Slice52 := by
  let Q1 : ℂ := (((v 10:ℂ))^2*((-1)+((-1)*(v 4:ℂ))+((-1)*(v 5:ℂ))+((-1)*((v 11:ℂ))^2)+((-2)*(v 11:ℂ))+((-1)*(v 11:ℂ)*(v 4:ℂ))+((-1)*(v 11:ℂ)*(v 5:ℂ))+((-1)*(v 4:ℂ)*(v 5:ℂ))+(phase (-(θ 3))*phase (θ 3)*((v 11:ℂ))^2)))
  let Q3 : ℂ := (((v 10:ℂ))^2*((v 11:ℂ))^2)
  have G : starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 5 2-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 5 2 = starRawGap (Function.update v 0 1) θ starWheelHighRows012346Slice52+Q1*(phase (θ 1)*phase (-(θ 1))-1)+Q3*(phase (θ 3)*phase (-(θ 3))-1) := by
    change ((-1:ℂ)^5)*(1)*(((-1:ℂ)^2)*((v 10:ℂ)*phase ((0 : Fin 6→ℝ) 1))*(((0)*(0)*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1)-(0)*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(1)-(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1)+(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)+(0)*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*(1)-(0)*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1)-((v 10:ℂ)*phase (-((0 : Fin 6→ℝ) 1)))*(0)*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1)+((v 10:ℂ)*phase (-((0 : Fin 6→ℝ) 1)))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(1)+((v 10:ℂ)*phase (-((0 : Fin 6→ℝ) 1)))*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1)-((v 10:ℂ)*phase (-((0 : Fin 6→ℝ) 1)))*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)-((v 10:ℂ)*phase (-((0 : Fin 6→ℝ) 1)))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*(1)+((v 10:ℂ)*phase (-((0 : Fin 6→ℝ) 1)))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1)+(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(0)*(0)*(1)-(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(1)-(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(0)*(0)*(1)+(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(1)+(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*(1)-(1-(v 8:ℂ)*phase ((0 : Fin 6→ℝ) 2))*((v 11:ℂ)*phase ((0 : Fin 6→ℝ) 3))*(0)*(1)-(0)*(0)*(0)*(1)+(0)*(0)*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1)+(0)*(0)*(0)*(1)-(0)*(0)*((v 11:ℂ)*phase (-((0 : Fin 6→ℝ) 3)))*(1)-(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1)+(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1))))-(((-1:ℂ)^5)*(1)*(((-1:ℂ)^2)*((v 10:ℂ)*phase (θ 1))*(((0)*(0)*((v 11:ℂ)*phase (-(θ 3)))*(1)-(0)*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(1)-(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1)+(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)+(0)*((v 11:ℂ)*phase (θ 3))*(0)*(1)-(0)*((v 11:ℂ)*phase (θ 3))*((v 11:ℂ)*phase (-(θ 3)))*(1)-((v 10:ℂ)*phase (-(θ 1)))*(0)*((v 11:ℂ)*phase (-(θ 3)))*(1)+((v 10:ℂ)*phase (-(θ 1)))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(1)+((v 10:ℂ)*phase (-(θ 1)))*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1)-((v 10:ℂ)*phase (-(θ 1)))*(1+(v 4:ℂ)+(v 11:ℂ))*(1+(v 5:ℂ)+(v 11:ℂ))*(1)-((v 10:ℂ)*phase (-(θ 1)))*((v 11:ℂ)*phase (θ 3))*(0)*(1)+((v 10:ℂ)*phase (-(θ 1)))*((v 11:ℂ)*phase (θ 3))*((v 11:ℂ)*phase (-(θ 3)))*(1)+(1-(v 8:ℂ)*phase (θ 2))*(0)*(0)*(1)-(1-(v 8:ℂ)*phase (θ 2))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(1)-(1-(v 8:ℂ)*phase (θ 2))*(0)*(0)*(1)+(1-(v 8:ℂ)*phase (θ 2))*(0)*(1+(v 5:ℂ)+(v 11:ℂ))*(1)+(1-(v 8:ℂ)*phase (θ 2))*((v 11:ℂ)*phase (θ 3))*(0)*(1)-(1-(v 8:ℂ)*phase (θ 2))*((v 11:ℂ)*phase (θ 3))*(0)*(1)-(0)*(0)*(0)*(1)+(0)*(0)*((v 11:ℂ)*phase (-(θ 3)))*(1)+(0)*(0)*(0)*(1)-(0)*(0)*((v 11:ℂ)*phase (-(θ 3)))*(1)-(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1)+(0)*(1+(v 4:ℂ)+(v 11:ℂ))*(0)*(1))))) = _
    simp [starWheelHighRows012346Slice52,Q1,Q3,starRawGap,starRawSum,starRawEval,starProd,starAngle,Function.update,phase_add,phase_zero,neg_add,neg_neg,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow] <;> push_cast <;> ring
  have R1 : phase (θ 1)*phase (-(θ 1))-1=0 := by rw [phase_unit,sub_self]
  have R3 : phase (θ 3)*phase (-(θ 3))-1=0 := by rw [phase_unit,sub_self]
  simpa only [R1,R3,mul_zero,add_zero,zero_add] using G
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
theorem starWheelHighZero012346Slice53 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 5 3-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 5 3=0 := by
  simp [starWheelSlice6,starWheelSlice5,starWheelHighLocal012346Matrix,Matrix.submatrix_apply,Fin.succAbove,Fin.succ]
theorem starWheelHighZero012346Slice54 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
  starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 5 4-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 5 4=0 := by
  simp [starWheelSlice6,starWheelSlice5,starWheelHighLocal012346Matrix,Matrix.submatrix_apply,Fin.succAbove,Fin.succ]
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
def starWheelHighRows012346Row5 : Fin 5→List StarRawTerm := ![starWheelHighRows012346Slice50,starWheelHighRows012346Slice51,starWheelHighRows012346Slice52,[],[]]
theorem starWheelHighGap012346Row5 (v : Fin 16→ℝ) (θ : Fin 6→ℝ)
  (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2) (h2 : v 5*v 6=v 15+(v 9)^2) (k : Fin 5) :
  starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 5 k-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 5 k=starRawGap (Function.update v 0 1) θ (starWheelHighRows012346Row5 k) := by
  fin_cases k
  · exact starWheelHighGap012346Slice50 v θ h0 h1 h2
  · exact starWheelHighGap012346Slice51 v θ h0 h1 h2
  · exact starWheelHighGap012346Slice52 v θ h0 h1 h2
  · change starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 5 3-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 5 3=starRawGap (Function.update v 0 1) θ []
    simpa [starRawGap,starRawSum] using starWheelHighZero012346Slice53 v θ
  · change starWheelSlice6 (starWheelHighLocal012346Matrix v 0) 5 4-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) 5 4=starRawGap (Function.update v 0 1) θ []
    simpa [starRawGap,starRawSum] using starWheelHighZero012346Slice54 v θ
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
def starWheelHighRows012346Table : Fin 6→Fin 5→List StarRawTerm := ![starWheelHighRows012346Row0,starWheelHighRows012346Row1,starWheelHighRows012346Row2,starWheelHighRows012346Row3,starWheelHighRows012346Row4,starWheelHighRows012346Row5]
def starWheelHighRows012346 : List StarRawTerm := (List.ofFn fun j => (List.ofFn (starWheelHighRows012346Table j)).flatten).flatten
theorem starWheelHighGap012346Slice (v : Fin 16→ℝ) (θ : Fin 6→ℝ) (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2) (h2 : v 5*v 6=v 15+(v 9)^2) (j : Fin 6) (k : Fin 5) :
 starWheelSlice6 (starWheelHighLocal012346Matrix v 0) j k-starWheelSlice6 (starWheelHighLocal012346Matrix v θ) j k=starRawGap (Function.update v 0 1) θ (starWheelHighRows012346Table j k) := by
  fin_cases j
  · exact starWheelHighGap012346Row0 v θ h0 h1 h2 k
  · exact starWheelHighGap012346Row1 v θ h0 h1 h2 k
  · exact starWheelHighGap012346Row2 v θ h0 h1 h2 k
  · exact starWheelHighGap012346Row3 v θ h0 h1 h2 k
  · exact starWheelHighGap012346Row4 v θ h0 h1 h2 k
  · exact starWheelHighGap012346Row5 v θ h0 h1 h2 k
theorem starWheelHighGap012346 (v : Fin 16→ℝ) (θ : Fin 6→ℝ) (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2) (h2 : v 5*v 6=v 15+(v 9)^2) :
  (starWheelHighLocal012346Matrix v 0).det-(starWheelHighLocal012346Matrix v θ).det=starRawGap (Function.update v 0 1) θ starWheelHighRows012346 := by
  rw [starWheelDetSix_slices,starWheelDetSix_slices]
  simp_rw [←Finset.sum_sub_distrib,starWheelHighGap012346Slice v θ h0 h1 h2]
  simp only [starWheelHighRows012346,starRawGap_finconcat]
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
lemma starWheelSymUpdated (d : StarScalarData) (j : Fin 6) :
    Function.update (starSymData d j).v 0 1 = (starSymData (starRadialAt d 1 (by norm_num)) j).v := by
  funext i
  fin_cases j <;> fin_cases i <;> rfl
lemma starWheelSymPSD (d : StarScalarData) (j : Fin 6)
    (h0 : d.v 1*d.v 2=d.v 13+(d.v 7)^2) (h1 : d.v 3*d.v 4=d.v 14+(d.v 8)^2)
    (h2 : d.v 5*d.v 6=d.v 15+(d.v 9)^2) :
    (starSymData d j).v 1*(starSymData d j).v 2=(starSymData d j).v 13+((starSymData d j).v 7)^2 ∧
    (starSymData d j).v 3*(starSymData d j).v 4=(starSymData d j).v 14+((starSymData d j).v 8)^2 ∧
    (starSymData d j).v 5*(starSymData d j).v 6=(starSymData d j).v 15+((starSymData d j).v 9)^2 := by
  have hr0 : d.v 2*d.v 1=d.v 13+(d.v 7)^2 := by rw [mul_comm]; exact h0
  have hr1 : d.v 4*d.v 3=d.v 14+(d.v 8)^2 := by rw [mul_comm]; exact h1
  have hr2 : d.v 6*d.v 5=d.v 15+(d.v 9)^2 := by rw [mul_comm]; exact h2
  fin_cases j
  · exact ⟨h0,h1,h2⟩
  · exact ⟨hr0,hr2,hr1⟩
  · exact ⟨h1,h2,h0⟩
  · exact ⟨hr1,hr0,hr2⟩
  · exact ⟨h2,h0,h1⟩
  · exact ⟨hr2,hr1,hr0⟩

theorem starWheelHubSymGap (d : StarScalarData) (θ : Fin 6→ℝ) (j : Fin 6)
    (h0 : d.v 1*d.v 2=d.v 13+(d.v 7)^2) (h1 : d.v 3*d.v 4=d.v 14+(d.v 8)^2)
    (h2 : d.v 5*d.v 6=d.v 15+(d.v 9)^2) :
    (starWheelHighLocal012346Matrix (starSymData d j).v 0).det-
      (starWheelHighLocal012346Matrix (starSymData d j).v (starSymTheta θ j)).det =
      starRawGap (starRadialAt d 1 (by norm_num)).v θ (starWheelHighRows012346.map (starSymTerm j)) := by
  have H := starWheelSymPSD d j h0 h1 h2
  rw [starSymPoly_gap,←starWheelSymUpdated]
  exact starWheelHighGap012346 (starSymData d j).v (starSymTheta θ j) H.1 H.2.1 H.2.2
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
lemma starWheelSixSymmetry1 (d : StarScalarData) (θ : Fin 6→ℝ) :
    (starWheelHighLocal012346Matrix (starSymData d 1).v (starSymTheta θ 1)).det =
      (starWheelHighLocal013456Matrix d.v θ).det := by
  let e : Equiv.Perm (Fin 6) := Equiv.ofBijective (![ 1,0,4,3,2,5] : Fin 6→Fin 6) (by decide)
  have E : starWheelHighLocal012346Matrix (starSymData d 1).v (starSymTheta θ 1) =
      (starWheelHighLocal013456Matrix d.v θ).submatrix e e := by
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [starWheelHighLocal012346Matrix,starWheelHighLocal013456Matrix,starSymData,starSymTheta,
        starSymSign,starSymScalarMap,starSymPhaseMap,e,Matrix.submatrix_apply,Equiv.ofBijective] <;> push_cast <;> ring
  rw [E,Matrix.det_submatrix_equiv_self]
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
lemma starWheelSixSymmetry2 (d : StarScalarData) (θ : Fin 6→ℝ) :
    (starWheelHighLocal012346Matrix (starSymData d 2).v (starSymTheta θ 2)).det =
      (starWheelHighLocal023456Matrix d.v θ).det := by
  let e : Equiv.Perm (Fin 6) := Equiv.ofBijective (![ 1,2,3,4,0,5] : Fin 6→Fin 6) (by decide)
  have E : starWheelHighLocal012346Matrix (starSymData d 2).v (starSymTheta θ 2) =
      (starWheelHighLocal023456Matrix d.v θ).submatrix e e := by
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [starWheelHighLocal012346Matrix,starWheelHighLocal023456Matrix,starSymData,starSymTheta,
        starSymSign,starSymScalarMap,starSymPhaseMap,e,Matrix.submatrix_apply,Equiv.ofBijective] <;> push_cast <;> ring
  rw [E,Matrix.det_submatrix_equiv_self]
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
lemma starWheelSixSymmetry3 (d : StarScalarData) (θ : Fin 6→ℝ) :
    (starWheelHighLocal012346Matrix (starSymData d 3).v (starSymTheta θ 3)).det =
      (starWheelHighLocal012356Matrix d.v θ).det := by
  let e : Equiv.Perm (Fin 6) := Equiv.ofBijective (![ 3,2,1,0,4,5] : Fin 6→Fin 6) (by decide)
  have E : starWheelHighLocal012346Matrix (starSymData d 3).v (starSymTheta θ 3) =
      (starWheelHighLocal012356Matrix d.v θ).submatrix e e := by
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [starWheelHighLocal012346Matrix,starWheelHighLocal012356Matrix,starSymData,starSymTheta,
        starSymSign,starSymScalarMap,starSymPhaseMap,e,Matrix.submatrix_apply,Equiv.ofBijective] <;> push_cast <;> ring
  rw [E,Matrix.det_submatrix_equiv_self]
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
lemma starWheelSixSymmetry4 (d : StarScalarData) (θ : Fin 6→ℝ) :
    (starWheelHighLocal012346Matrix (starSymData d 4).v (starSymTheta θ 4)).det =
      (starWheelHighLocal012456Matrix d.v θ).det := by
  let e : Equiv.Perm (Fin 6) := Equiv.ofBijective (![ 3,4,0,1,2,5] : Fin 6→Fin 6) (by decide)
  have E : starWheelHighLocal012346Matrix (starSymData d 4).v (starSymTheta θ 4) =
      (starWheelHighLocal012456Matrix d.v θ).submatrix e e := by
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [starWheelHighLocal012346Matrix,starWheelHighLocal012456Matrix,starSymData,starSymTheta,
        starSymSign,starSymScalarMap,starSymPhaseMap,e,Matrix.submatrix_apply,Equiv.ofBijective] <;> push_cast <;> ring
  rw [E,Matrix.det_submatrix_equiv_self]
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
lemma starWheelSixSymmetry5 (d : StarScalarData) (θ : Fin 6→ℝ) :
    (starWheelHighLocal012346Matrix (starSymData d 5).v (starSymTheta θ 5)).det =
      (starWheelHighLocal123456Matrix d.v θ).det := by
  let e : Equiv.Perm (Fin 6) := Equiv.ofBijective (![ 4,3,2,1,0,5] : Fin 6→Fin 6) (by decide)
  have E : starWheelHighLocal012346Matrix (starSymData d 5).v (starSymTheta θ 5) =
      (starWheelHighLocal123456Matrix d.v θ).submatrix e e := by
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [starWheelHighLocal012346Matrix,starWheelHighLocal123456Matrix,starSymData,starSymTheta,
        starSymSign,starSymScalarMap,starSymPhaseMap,e,Matrix.submatrix_apply,Equiv.ofBijective] <;> push_cast <;> ring
  rw [E,Matrix.det_submatrix_equiv_self]
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Matrix
open scoped Matrix BigOperators
theorem starWheelHighGap013456Sym (d : StarScalarData) (θ : Fin 6→ℝ)
    (h0 : d.v 1*d.v 2=d.v 13+(d.v 7)^2) (h1 : d.v 3*d.v 4=d.v 14+(d.v 8)^2)
    (h2 : d.v 5*d.v 6=d.v 15+(d.v 9)^2) :
    (starWheelHighLocal013456Matrix d.v 0).det-(starWheelHighLocal013456Matrix d.v θ).det =
      starRawGap (starRadialAt d 1 (by norm_num)).v θ (starWheelHighRows012346.map (starSymTerm 1)) := by
  rw [←starWheelSixSymmetry1 d 0,←starWheelSixSymmetry1 d θ,starSymTheta_zero]
  exact starWheelHubSymGap d θ 1 h0 h1 h2
theorem starWheelHighGap023456Sym (d : StarScalarData) (θ : Fin 6→ℝ)
    (h0 : d.v 1*d.v 2=d.v 13+(d.v 7)^2) (h1 : d.v 3*d.v 4=d.v 14+(d.v 8)^2)
    (h2 : d.v 5*d.v 6=d.v 15+(d.v 9)^2) :
    (starWheelHighLocal023456Matrix d.v 0).det-(starWheelHighLocal023456Matrix d.v θ).det =
      starRawGap (starRadialAt d 1 (by norm_num)).v θ (starWheelHighRows012346.map (starSymTerm 2)) := by
  rw [←starWheelSixSymmetry2 d 0,←starWheelSixSymmetry2 d θ,starSymTheta_zero]
  exact starWheelHubSymGap d θ 2 h0 h1 h2
theorem starWheelHighGap012356Sym (d : StarScalarData) (θ : Fin 6→ℝ)
    (h0 : d.v 1*d.v 2=d.v 13+(d.v 7)^2) (h1 : d.v 3*d.v 4=d.v 14+(d.v 8)^2)
    (h2 : d.v 5*d.v 6=d.v 15+(d.v 9)^2) :
    (starWheelHighLocal012356Matrix d.v 0).det-(starWheelHighLocal012356Matrix d.v θ).det =
      starRawGap (starRadialAt d 1 (by norm_num)).v θ (starWheelHighRows012346.map (starSymTerm 3)) := by
  rw [←starWheelSixSymmetry3 d 0,←starWheelSixSymmetry3 d θ,starSymTheta_zero]
  exact starWheelHubSymGap d θ 3 h0 h1 h2
theorem starWheelHighGap012456Sym (d : StarScalarData) (θ : Fin 6→ℝ)
    (h0 : d.v 1*d.v 2=d.v 13+(d.v 7)^2) (h1 : d.v 3*d.v 4=d.v 14+(d.v 8)^2)
    (h2 : d.v 5*d.v 6=d.v 15+(d.v 9)^2) :
    (starWheelHighLocal012456Matrix d.v 0).det-(starWheelHighLocal012456Matrix d.v θ).det =
      starRawGap (starRadialAt d 1 (by norm_num)).v θ (starWheelHighRows012346.map (starSymTerm 4)) := by
  rw [←starWheelSixSymmetry4 d 0,←starWheelSixSymmetry4 d θ,starSymTheta_zero]
  exact starWheelHubSymGap d θ 4 h0 h1 h2
theorem starWheelHighGap123456Sym (d : StarScalarData) (θ : Fin 6→ℝ)
    (h0 : d.v 1*d.v 2=d.v 13+(d.v 7)^2) (h1 : d.v 3*d.v 4=d.v 14+(d.v 8)^2)
    (h2 : d.v 5*d.v 6=d.v 15+(d.v 9)^2) :
    (starWheelHighLocal123456Matrix d.v 0).det-(starWheelHighLocal123456Matrix d.v θ).det =
      starRawGap (starRadialAt d 1 (by norm_num)).v θ (starWheelHighRows012346.map (starSymTerm 5)) := by
  rw [←starWheelSixSymmetry5 d 0,←starWheelSixSymmetry5 d θ,starSymTheta_zero]
  exact starWheelHubSymGap d θ 5 h0 h1 h2
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
def starWheelSixRepCanonicalRaw : List StarRawTerm := [⟨2,⟨[0,0,0,0,0,0,1,3,10,11],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,3,11],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,4,5,10],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,4,10],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,4,10,11],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,5,8],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,1,5,8,10],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,5,8,10],[(0,0),(1,1),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,5,10,11],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,8,10],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,8,10],[(0,0),(1,1),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,1,8,10,11],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,8,10,11],[(0,0),(1,0),(2,1),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,8,10,11],[(0,0),(1,1),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,1,8,10,11],[(0,0),(1,1),(2,1),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,8,11],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,8,11],[(0,0),(1,0),(2,1),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,10,11],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,10,11],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,10,11],[(0,0),(1,1),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,3,11],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,3,11,12],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,5,8],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,2,5,8,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,8,11],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,8,11],[(0,0),(1,0),(2,1),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,2,8,11,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,8,11,12],[(0,0),(1,0),(2,1),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,8,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,10,11],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,10,11,12],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,5,7],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,3,5,7,11],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,7,11],[(0,1),(1,0),(2,0),(3,-1),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,3,7,11],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,7,11],[(0,1),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,10,11],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,10,11,12],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,11,12],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,11,13],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,5,7],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,4,5,7,10],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,5,7,10],[(0,1),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,5,10,12],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,7,10],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,7,10],[(0,1),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,4,7,10,11],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,7,10,11],[(0,1),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,7,11],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,10,11,12],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,10,12],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,8],[(0,1),(1,0),(2,-1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,8],[(0,1),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,8,10],[(0,1),(1,1),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,10],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,5,7,10,11],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,10,11],[(0,1),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,11],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,5,7,14],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,8,10],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,5,8,10,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,8,10,12],[(0,0),(1,1),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,8,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,5,8,13],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,10,11,12],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,8,10],[(0,1),(1,1),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,8,10,11],[(0,1),(1,1),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,7,8,10,11],[(0,1),(1,1),(2,1),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,8,11],[(0,1),(1,0),(2,-1),(3,-1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,8,11],[(0,1),(1,0),(2,-1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,8,11],[(0,1),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,8,11],[(0,1),(1,0),(2,1),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,10,11],[(0,1),(1,0),(2,0),(3,-1),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,7,10,11],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,10,11],[(0,1),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,10,11],[(0,1),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,10,11],[(0,1),(1,1),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,7,11,14],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,14],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,10,11],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,10,11],[(0,0),(1,0),(2,1),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,8,10,11,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,10,11,12],[(0,0),(1,0),(2,1),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,10,11,12],[(0,0),(1,1),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,8,10,11,12],[(0,0),(1,1),(2,1),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,10,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,10,12],[(0,0),(1,1),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,11,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,11,12],[(0,0),(1,0),(2,1),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,8,11,13],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,11,13],[(0,0),(1,0),(2,1),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,13],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,10,11,12],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,10,11,12],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,10,11,12],[(0,0),(1,1),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,10,11,13],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩]
theorem starWheelSixRepCanonicalExact :
    starRawScalarNormalize (starPhaseGroupsExpand (starWheelCanonicalGroups starWheelHighRows012346)) =
      starWheelSixRepCanonicalRaw := by decide +kernel
theorem starWheelSixRepCanonical_gap_re (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
    (starRawGap v θ starWheelHighRows012346).re=(starRawGap v θ starWheelSixRepCanonicalRaw).re :=
  starWheelCanonical_eq_of_normalized v θ _ _ starWheelSixRepCanonicalExact
theorem starWheelSixRepCanonical_sym_gap_re (d : StarScalarData) (θ : Fin 6→ℝ) (j : Fin 6) :
    (starRawGap d.v θ (starWheelHighRows012346.map (starSymTerm j))).re =
      (starRawGap d.v θ (starWheelSixRepCanonicalRaw.map (starSymTerm j))).re := by
  rw [starSymPoly_gap,starSymPoly_gap,starWheelSixRepCanonical_gap_re]
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
def starWheelSixRepSymCanonical1 : List StarRawTerm := [⟨2,⟨[0,0,0,0,0,0,1,4,9],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,1,4,9,10],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,6,10,11],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,6,11],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,9,10],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,1,9,10,11],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,9,10,11],[(0,0),(1,0),(2,0),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,9,11],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,9,11],[(0,0),(1,0),(2,0),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,10,11,12],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,11,12],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,4,5,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,4,9],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,2,4,9,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,4,9,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,4,11,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,5,11,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,5,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,6,11],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,6,11,12],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,9,11],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,9,11],[(0,0),(1,0),(2,0),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,2,9,11,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,9,11,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,9,11,12],[(0,0),(1,0),(2,0),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,2,9,11,12],[(0,0),(1,0),(2,0),(3,1),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,9,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,9,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,11,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,11,12],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,11,12],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,5,7],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,4,5,7,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,5,7,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,5,10,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,6,7],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,4,6,7,11],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,7,9],[(0,1),(1,0),(2,0),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,7,9],[(0,1),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,7,9,12],[(0,1),(1,0),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,7,11],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,4,7,11,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,7,11,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,7,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,4,7,15],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,9,10],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,4,9,10,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,9,10,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,9,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,4,9,13],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,10,11,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,11],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,5,7,11,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,11,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,10,11,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,10,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,7,11],[(0,1),(1,0),(2,0),(3,-1),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,6,7,11],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,7,11],[(0,1),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,10,11],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,10,11,12],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,11,12],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,11,13],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,9,11],[(0,1),(1,0),(2,0),(3,-1),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,9,11],[(0,1),(1,0),(2,0),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,9,11],[(0,1),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,9,11],[(0,1),(1,0),(2,0),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,9,11,12],[(0,1),(1,0),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,7,9,11,12],[(0,1),(1,0),(2,0),(3,1),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,9,12],[(0,1),(1,0),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,11,12],[(0,1),(1,0),(2,0),(3,-1),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,7,11,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,11,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,11,12],[(0,1),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,11,12],[(0,1),(1,0),(2,0),(3,1),(4,0),(5,1)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,7,11,15],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,15],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,10,11],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,10,11],[(0,0),(1,0),(2,0),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,9,10,11,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,10,11,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,10,11,12],[(0,0),(1,0),(2,0),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,9,10,11,12],[(0,0),(1,0),(2,0),(3,1),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,10,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,10,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,11,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,11,12],[(0,0),(1,0),(2,0),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,9,11,13],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,11,13],[(0,0),(1,0),(2,0),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,13],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,10,11,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,10,11,12],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,10,11,12],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,11,12,13],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩]
theorem starWheelSixRepSymCanonical1_exact :
    starRawScalarNormalize (starPhaseGroupsExpand (starWheelCanonicalGroups (starWheelSixRepCanonicalRaw.map (starSymTerm 1))))=starWheelSixRepSymCanonical1 := by decide +kernel
theorem starWheelSixRepSymCanonical1_gap_re (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
    (starRawGap v θ (starWheelSixRepCanonicalRaw.map (starSymTerm 1))).re=(starRawGap v θ starWheelSixRepSymCanonical1).re :=
  starWheelCanonical_eq_of_normalized v θ _ _ starWheelSixRepSymCanonical1_exact
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
def starWheelSixRepSymCanonical2 : List StarRawTerm := [⟨2,⟨[0,0,0,0,0,0,1,3,6,11],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,3,9],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,1,3,9,11],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,3,9,11],[(0,0),(1,0),(2,0),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,3,11,12],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,4,9],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,1,4,9,10],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,5,8],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,1,5,8,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,6,8],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,1,6,8,11],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,6,8,11],[(0,0),(1,0),(2,1),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,6,10,11],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,8,9],[(0,0),(1,0),(2,1),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,8,9],[(0,0),(1,0),(2,1),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,8,9,11],[(0,0),(1,0),(2,1),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,8,11],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,1,8,11,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,8,11,12],[(0,0),(1,0),(2,1),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,8,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,1,8,15],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,9,10],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,1,9,10,11],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,9,10,11],[(0,0),(1,0),(2,0),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,9,11],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,1,9,14],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,10,11,12],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,5,11,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,5,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,6,11],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,6,11,12],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,9,11],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,9,11],[(0,0),(1,0),(2,0),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,3,9,11,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,9,11,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,9,11,12],[(0,0),(1,0),(2,0),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,3,9,11,12],[(0,0),(1,0),(2,0),(3,1),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,9,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,9,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,11,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,11,12],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,11,12],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,5,10,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,5,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,9,10],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,4,9,10,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,9,10,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,9,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,9,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,10,11,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,11,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,8,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,-1)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,5,8,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,8,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,10,11,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,10,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,11,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,12,14],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,8,11],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,8,11],[(0,0),(1,0),(2,1),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,6,8,11,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,8,11,12],[(0,0),(1,0),(2,1),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,8,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,10,11],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,10,11,12],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,9,11],[(0,0),(1,0),(2,1),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,9,11,12],[(0,0),(1,0),(2,1),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,8,9,11,12],[(0,0),(1,0),(2,1),(3,1),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,9,12],[(0,0),(1,0),(2,1),(3,0),(4,-1),(5,-1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,9,12],[(0,0),(1,0),(2,1),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,9,12],[(0,0),(1,0),(2,1),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,9,12],[(0,0),(1,0),(2,1),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,11,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,-1)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,8,11,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,11,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,11,12],[(0,0),(1,0),(2,1),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,11,12],[(0,0),(1,0),(2,1),(3,1),(4,0),(5,1)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,8,12,15],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,15],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,10,11],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,10,11],[(0,0),(1,0),(2,0),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,9,10,11,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,10,11,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,10,11,12],[(0,0),(1,0),(2,0),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,9,10,11,12],[(0,0),(1,0),(2,0),(3,1),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,10,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,10,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,11,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,11,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,9,12,14],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,12,14],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,14],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,10,11,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,10,11,12],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,10,11,12],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,11,12,14],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩]
theorem starWheelSixRepSymCanonical2_exact :
    starRawScalarNormalize (starPhaseGroupsExpand (starWheelCanonicalGroups (starWheelSixRepCanonicalRaw.map (starSymTerm 2))))=starWheelSixRepSymCanonical2 := by decide +kernel
theorem starWheelSixRepSymCanonical2_gap_re (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
    (starRawGap v θ (starWheelSixRepCanonicalRaw.map (starSymTerm 2))).re=(starRawGap v θ starWheelSixRepSymCanonical2).re :=
  starWheelCanonical_eq_of_normalized v θ _ _ starWheelSixRepSymCanonical2_exact
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
def starWheelSixRepSymCanonical3 : List StarRawTerm := [⟨2,⟨[0,0,0,0,0,0,1,4,6,10],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,4,10],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,4,10,12],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,6,8],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,1,6,8,10],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,6,8,10],[(0,0),(1,1),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,6,10,11],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,8,10],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,8,10],[(0,0),(1,1),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,1,8,10,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,8,10,12],[(0,0),(1,1),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,8,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,10,11],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,10,11,12],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,3,11,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,3,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,4,10,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,4,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,6,8],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,2,6,8,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,8,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,-1)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,2,8,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,8,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,10,11,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,10,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,11,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,12,14],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,6,7],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,3,6,7,11],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,7,11],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,3,7,11,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,7,11,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,7,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,7,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,10,11,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,10,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,6,7],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,4,6,7,10],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,6,7,10],[(0,1),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,6,10,12],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,7,10],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,7,10],[(0,1),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,4,7,10,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,7,10,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,7,10,12],[(0,1),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,4,7,10,12],[(0,1),(1,1),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,7,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,7,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,10,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,10,12],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,10,12],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,7,8],[(0,1),(1,0),(2,-1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,7,8],[(0,1),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,7,8,10],[(0,1),(1,1),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,7,10],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,6,7,10,11],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,7,10,11],[(0,1),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,7,11],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,6,7,14],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,8,10],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,6,8,10,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,8,10,12],[(0,0),(1,1),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,8,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,6,8,13],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,10,11,12],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,8,10],[(0,1),(1,1),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,8,10,12],[(0,1),(1,1),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,7,8,10,12],[(0,1),(1,1),(2,1),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,8,12],[(0,1),(1,0),(2,-1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,8,12],[(0,1),(1,0),(2,-1),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,8,12],[(0,1),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,8,12],[(0,1),(1,0),(2,1),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,10,11],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,10,11],[(0,1),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,7,10,11,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,10,11,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,10,11,12],[(0,1),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,7,10,11,12],[(0,1),(1,1),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,10,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,10,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,11,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,11,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,7,12,14],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,12,14],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,14],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,10,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,-1)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,8,10,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,10,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,10,12],[(0,0),(1,1),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,10,12],[(0,0),(1,1),(2,1),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,8,12,13],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,13],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,10,11,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,10,11,12],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,10,11,12],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,10,12,14],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩]
theorem starWheelSixRepSymCanonical3_exact :
    starRawScalarNormalize (starPhaseGroupsExpand (starWheelCanonicalGroups (starWheelSixRepCanonicalRaw.map (starSymTerm 3))))=starWheelSixRepSymCanonical3 := by decide +kernel
theorem starWheelSixRepSymCanonical3_gap_re (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
    (starRawGap v θ (starWheelSixRepCanonicalRaw.map (starSymTerm 3))).re=(starRawGap v θ starWheelSixRepSymCanonical3).re :=
  starWheelCanonical_eq_of_normalized v θ _ _ starWheelSixRepSymCanonical3_exact
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
def starWheelSixRepSymCanonical4 : List StarRawTerm := [⟨2,⟨[0,0,0,0,0,0,1,3,9],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,1,3,9,10],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,5,10],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,5,10,12],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,6,10],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,6,10,11],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,1,9,10],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,9,10],[(0,0),(1,1),(2,0),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,9,10],[(0,0),(1,1),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,10,11],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,10,11,12],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,10,12],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,10,15],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,3,5,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,3,9],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,2,3,9,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,3,9,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,3,11,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,5,10,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,5,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,9,10],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,2,9,10,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,9,10,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,9,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,9,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,10,11,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,11,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,5,7],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,3,5,7,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,5,7,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,5,10,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,6,7],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,3,6,7,11],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,7,9],[(0,1),(1,0),(2,0),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,7,9],[(0,1),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,7,9,12],[(0,1),(1,0),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,7,11],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,3,7,11,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,7,11,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,7,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,3,7,15],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,9,10],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,3,9,10,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,9,10,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,9,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,3,9,13],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,10,11,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,10],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,10],[(0,1),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,5,7,10,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,10,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,10,12],[(0,1),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,5,7,10,12],[(0,1),(1,1),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,10,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,10,12],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,10,12],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,7,10],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,7,10],[(0,1),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,6,7,10,11],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,7,10,11],[(0,1),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,7,11],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,10,11,12],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,10,12],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,9,10],[(0,1),(1,0),(2,0),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,9,10],[(0,1),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,9,10],[(0,1),(1,1),(2,0),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,9,10],[(0,1),(1,1),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,9,10,12],[(0,1),(1,0),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,7,9,10,12],[(0,1),(1,1),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,9,12],[(0,1),(1,0),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,10,11],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,10,11],[(0,1),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,7,10,11,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,10,11,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,10,11,12],[(0,1),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,7,10,11,12],[(0,1),(1,1),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,10,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,10,12],[(0,1),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,7,10,15],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,10,15],[(0,1),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,11,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,11,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,15],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,9,10,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,10,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,10,12],[(0,0),(1,1),(2,0),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,10,12],[(0,0),(1,1),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,10,12],[(0,0),(1,1),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,9,10,13],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,13],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,10,11,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,10,11,12],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,10,11,12],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,10,12,15],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩]
theorem starWheelSixRepSymCanonical4_exact :
    starRawScalarNormalize (starPhaseGroupsExpand (starWheelCanonicalGroups (starWheelSixRepCanonicalRaw.map (starSymTerm 4))))=starWheelSixRepSymCanonical4 := by decide +kernel
theorem starWheelSixRepSymCanonical4_gap_re (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
    (starRawGap v θ (starWheelSixRepCanonicalRaw.map (starSymTerm 4))).re=(starRawGap v θ starWheelSixRepSymCanonical4).re :=
  starWheelCanonical_eq_of_normalized v θ _ _ starWheelSixRepSymCanonical4_exact
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
def starWheelSixRepSymCanonical5 : List StarRawTerm := [⟨2,⟨[0,0,0,0,0,0,2,3,6,11],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,3,9],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,2,3,9,11],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,3,9,11],[(0,0),(1,0),(2,0),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,3,11,12],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,4,9],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,2,4,9,10],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,5,8],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,2,5,8,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,6,8],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,2,6,8,11],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,6,8,11],[(0,0),(1,0),(2,1),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,6,10,11],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,8,9],[(0,0),(1,0),(2,1),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,8,9],[(0,0),(1,0),(2,1),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,8,9,11],[(0,0),(1,0),(2,1),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,8,11],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,2,8,11,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,8,11,12],[(0,0),(1,0),(2,1),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,8,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,2,8,15],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,9,10],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,2,9,10,11],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,9,10,11],[(0,0),(1,0),(2,0),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,9,11],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,2,9,14],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,10,11,12],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,6,10,11],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,6,11],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,9,10],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,3,9,10,11],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,9,10,11],[(0,0),(1,0),(2,0),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,9,11],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,9,11],[(0,0),(1,0),(2,0),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,10,11,12],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,11,12],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,5,10],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,5,10,12],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,6,10],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,6,10,11],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,4,9,10],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,9,10],[(0,0),(1,1),(2,0),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,9,10],[(0,0),(1,1),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,10,11],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,10,11,12],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,10,12],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,10,15],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,8,10],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,8,10],[(0,0),(1,1),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,5,8,10,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,8,10,12],[(0,0),(1,1),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,8,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,10,11],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,10,11,12],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,8,10],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,8,10],[(0,0),(1,1),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,6,8,10,11],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,8,10,11],[(0,0),(1,0),(2,1),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,8,10,11],[(0,0),(1,1),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,6,8,10,11],[(0,0),(1,1),(2,1),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,8,11],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,8,11],[(0,0),(1,0),(2,1),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,10,11],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,10,11],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,10,11],[(0,0),(1,1),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,9,10],[(0,0),(1,0),(2,1),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,9,10],[(0,0),(1,0),(2,1),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,9,10],[(0,0),(1,1),(2,1),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,9,10],[(0,0),(1,1),(2,1),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,9,10,11],[(0,0),(1,0),(2,1),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,8,9,10,11],[(0,0),(1,1),(2,1),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,9,11],[(0,0),(1,0),(2,1),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,10,11],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,10,11],[(0,0),(1,1),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,8,10,11,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,10,11,12],[(0,0),(1,0),(2,1),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,10,11,12],[(0,0),(1,1),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,8,10,11,12],[(0,0),(1,1),(2,1),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,10,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,10,12],[(0,0),(1,1),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,8,10,15],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,10,15],[(0,0),(1,1),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,11,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,11,12],[(0,0),(1,0),(2,1),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,15],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,9,10,11],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,10,11],[(0,0),(1,0),(2,0),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,10,11],[(0,0),(1,1),(2,0),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,10,11],[(0,0),(1,1),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,10,11],[(0,0),(1,1),(2,0),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,9,10,14],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,14],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,10,11,12],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,10,11,12],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,10,11,12],[(0,0),(1,1),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,10,11,15],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩]
theorem starWheelSixRepSymCanonical5_exact :
    starRawScalarNormalize (starPhaseGroupsExpand (starWheelCanonicalGroups (starWheelSixRepCanonicalRaw.map (starSymTerm 5))))=starWheelSixRepSymCanonical5 := by decide +kernel
theorem starWheelSixRepSymCanonical5_gap_re (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
    (starRawGap v θ (starWheelSixRepCanonicalRaw.map (starSymTerm 5))).re=(starRawGap v θ starWheelSixRepSymCanonical5).re :=
  starWheelCanonical_eq_of_normalized v θ _ _ starWheelSixRepSymCanonical5_exact
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Polynomial
open scoped BigOperators
def starWheelHighGlobalCompact6 : List StarRawTerm := starWheelHighCanonical012345++starWheelSixRepCanonicalRaw++starWheelSixRepSymCanonical3++starWheelSixRepSymCanonical4++starWheelSixRepSymCanonical1++starWheelSixRepSymCanonical2++starWheelSixRepSymCanonical5
theorem starWheelHighGlobalCompact6_gap_re (d : StarScalarData) (θ : Fin 6→ℝ)
    (h0 : d.v 1*d.v 2=d.v 13+(d.v 7)^2) (h1 : d.v 3*d.v 4=d.v 14+(d.v 8)^2)
    (h2 : d.v 5*d.v 6=d.v 15+(d.v 9)^2) :
    ((starDegreeGap d.v θ).coeff 6).re =
      (starRawGap (starRadialAt d 1 (by norm_num)).v θ starWheelHighGlobalCompact6).re := by
  rw [starWheelHighPrincipalGap6,
    starWheelHighGap012345 d.v θ h0 h1 h2,starWheelHighGap012346 d.v θ h0 h1 h2,
    starWheelHighGap012356Sym d θ h0 h1 h2,starWheelHighGap012456Sym d θ h0 h1 h2,
    starWheelHighGap013456Sym d θ h0 h1 h2,starWheelHighGap023456Sym d θ h0 h1 h2,
    starWheelHighGap123456Sym d θ h0 h1 h2]
  simp only [starWheelHighGlobalCompact6,starRawGap_append,Complex.add_re]
  simp only [starWheelHighCanonical012345_gap_re,starWheelSixRepCanonical_gap_re,
    starWheelSixRepCanonical_sym_gap_re,starWheelSixRepSymCanonical1_gap_re,
    starWheelSixRepSymCanonical2_gap_re,starWheelSixRepSymCanonical3_gap_re,
    starWheelSixRepSymCanonical4_gap_re,starWheelSixRepSymCanonical5_gap_re]
  simp only [starRadialAt]
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
def starWheelAngularCanonicalTarget6 : List StarRawTerm := [⟨2,⟨[0,0,0,0,0,0,1,3,6,11],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,1,3,9],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,1,3,9,10],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,3,9,10,11],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,1,3,9,11],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,3,9,11],[(0,0),(1,0),(2,0),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,3,10,11],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,3,11],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,3,11,12],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,4,5,10],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,4,6,10],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,1,4,9],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨12,⟨[0,0,0,0,0,0,1,4,9,10],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,1,4,10],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,4,10,11],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,4,10,12],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,1,5,8],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,1,5,8,10],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,5,8,10],[(0,0),(1,1),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,5,8,10,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,1,5,8,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,5,10],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,5,10,11],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,5,10,12],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,1,6,8],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,1,6,8,10],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,6,8,10],[(0,0),(1,1),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,6,8,10,11],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,1,6,8,11],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,6,8,11],[(0,0),(1,0),(2,1),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,6,10],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,1,6,10,11],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,1,6,10,11],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,6,11],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,1,8,9],[(0,0),(1,0),(2,1),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,1,8,9],[(0,0),(1,0),(2,1),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,8,9,10],[(0,0),(1,0),(2,1),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,8,9,10],[(0,0),(1,0),(2,1),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,8,9,11],[(0,0),(1,0),(2,1),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,1,8,10],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,1,8,10],[(0,0),(1,1),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,1,8,10,11],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,8,10,11],[(0,0),(1,0),(2,1),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,8,10,11],[(0,0),(1,1),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,1,8,10,11],[(0,0),(1,1),(2,1),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,8,10,11,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,1,8,10,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,8,10,12],[(0,0),(1,1),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,8,10,15],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,1,8,11],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,8,11],[(0,0),(1,0),(2,1),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,1,8,11,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,8,11,12],[(0,0),(1,0),(2,1),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,1,8,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,1,8,15],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨10,⟨[0,0,0,0,0,0,1,9,10],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,9,10],[(0,0),(1,1),(2,0),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,9,10],[(0,0),(1,1),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨12,⟨[0,0,0,0,0,0,1,9,10,11],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,1,9,10,11],[(0,0),(1,0),(2,0),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,9,10,14],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,1,9,11],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,9,11],[(0,0),(1,0),(2,0),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,1,9,14],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,10,11],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,1,10,11],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,10,11],[(0,0),(1,1),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,1,10,11,12],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,1,10,11,12],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,10,12],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,10,15],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,1,11,12],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,3,5,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,3,6,11],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,2,3,9],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,2,3,9,11],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,3,9,11],[(0,0),(1,0),(2,0),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,3,9,11,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,2,3,9,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,3,9,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,3,11],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,2,3,11,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,2,3,11,12],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,3,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,4,5,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,2,4,9],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,2,4,9,10],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,4,9,10,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,2,4,9,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,4,9,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,4,10,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,4,11,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,4,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,2,5,8],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨12,⟨[0,0,0,0,0,0,2,5,8,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,5,10,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,5,11,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,2,5,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,2,6,8],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,2,6,8,11],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,6,8,11],[(0,0),(1,0),(2,1),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,6,8,11,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,2,6,8,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,6,10,11],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,6,11],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,6,11,12],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,2,8,9],[(0,0),(1,0),(2,1),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,2,8,9],[(0,0),(1,0),(2,1),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,8,9,11],[(0,0),(1,0),(2,1),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,8,9,12],[(0,0),(1,0),(2,1),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,8,9,12],[(0,0),(1,0),(2,1),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,2,8,11],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,8,11],[(0,0),(1,0),(2,1),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨12,⟨[0,0,0,0,0,0,2,8,11,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,2,8,11,12],[(0,0),(1,0),(2,1),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,8,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,-1)]⟩⟩,
  ⟨10,⟨[0,0,0,0,0,0,2,8,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,8,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,8,12,15],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,2,8,15],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,2,9,10],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,2,9,10,11],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,9,10,11],[(0,0),(1,0),(2,0),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,9,10,11,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,2,9,10,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,9,10,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,2,9,11],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,9,11],[(0,0),(1,0),(2,0),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,2,9,11,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,9,11,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,9,11,12],[(0,0),(1,0),(2,0),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,2,9,11,12],[(0,0),(1,0),(2,0),(3,1),(4,1),(5,1)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,2,9,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,2,9,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,9,12,14],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,2,9,14],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,10,11],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,2,10,11,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,2,10,11,12],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,10,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,2,11,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,11,12],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,11,12],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,2,12,14],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,3,5,7],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,3,5,7,11],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,5,7,11,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,3,5,7,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,5,7,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,5,10,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,5,11,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,5,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,3,6,7],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨12,⟨[0,0,0,0,0,0,3,6,7,11],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,6,10,11],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,3,6,11],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,6,11,12],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,3,7,9],[(0,1),(1,0),(2,0),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,3,7,9],[(0,1),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,7,9,11],[(0,1),(1,0),(2,0),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,7,9,11],[(0,1),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,7,9,12],[(0,1),(1,0),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,7,11],[(0,1),(1,0),(2,0),(3,-1),(4,0),(5,0)]⟩⟩,
  ⟨10,⟨[0,0,0,0,0,0,3,7,11],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,7,11],[(0,1),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨12,⟨[0,0,0,0,0,0,3,7,11,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,3,7,11,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,7,11,15],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,3,7,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,7,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,3,7,15],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,3,9,10],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,3,9,10,11],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,9,10,11],[(0,0),(1,0),(2,0),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,9,10,11,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,3,9,10,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,9,10,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,3,9,11],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,3,9,11],[(0,0),(1,0),(2,0),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,3,9,11,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,9,11,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,9,11,12],[(0,0),(1,0),(2,0),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,3,9,11,12],[(0,0),(1,0),(2,0),(3,1),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,9,11,13],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,3,9,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,9,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,3,9,13],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,10,11],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,3,10,11,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,3,10,11,12],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,10,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,11,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,3,11,12],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,11,12],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,3,11,13],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,4,5,7],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,4,5,7,10],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,5,7,10],[(0,1),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,5,7,10,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,4,5,7,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,5,7,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,5,10],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,4,5,10,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,4,5,10,12],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,5,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,4,6,7],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,4,6,7,10],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,6,7,10],[(0,1),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,6,7,10,11],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,4,6,7,11],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,6,10],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,6,10,11],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,6,10,12],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,4,7,9],[(0,1),(1,0),(2,0),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,4,7,9],[(0,1),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,7,9,10],[(0,1),(1,0),(2,0),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,7,9,10],[(0,1),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,7,9,12],[(0,1),(1,0),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,4,7,10],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,4,7,10],[(0,1),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,4,7,10,11],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,7,10,11],[(0,1),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,7,10,11,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,4,7,10,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,7,10,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,7,10,12],[(0,1),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,4,7,10,12],[(0,1),(1,1),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,7,10,15],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,4,7,11],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,4,7,11,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,7,11,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,4,7,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,7,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,4,7,15],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨10,⟨[0,0,0,0,0,0,4,9,10],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,9,10],[(0,0),(1,1),(2,0),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,9,10],[(0,0),(1,1),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨12,⟨[0,0,0,0,0,0,4,9,10,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,4,9,10,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,9,10,13],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,4,9,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,9,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,4,9,13],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,10,11],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,4,10,11,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,4,10,11,12],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,10,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,4,10,12],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,10,12],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,10,15],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,4,11,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,5,7,8],[(0,1),(1,0),(2,-1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,5,7,8],[(0,1),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,8,10],[(0,1),(1,1),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,8,12],[(0,1),(1,0),(2,-1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,8,12],[(0,1),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,5,7,10],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,10],[(0,1),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,5,7,10,11],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,10,11],[(0,1),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,10,11,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,5,7,10,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,10,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,10,12],[(0,1),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,5,7,10,12],[(0,1),(1,1),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,5,7,11],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,5,7,11,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,11,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,5,7,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,5,7,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,7,12,14],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,5,7,14],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,5,8,10],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,8,10],[(0,0),(1,1),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨12,⟨[0,0,0,0,0,0,5,8,10,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,5,8,10,12],[(0,0),(1,1),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,8,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,-1)]⟩⟩,
  ⟨10,⟨[0,0,0,0,0,0,5,8,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,8,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,8,12,13],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,5,8,13],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,10,11],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,5,10,11,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,5,10,11,12],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,5,10,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,10,12],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,10,12],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,11,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,5,12,14],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,6,7,8],[(0,1),(1,0),(2,-1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,6,7,8],[(0,1),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,7,8,10],[(0,1),(1,1),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,7,8,11],[(0,1),(1,0),(2,-1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,7,8,11],[(0,1),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,6,7,10],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,7,10],[(0,1),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨12,⟨[0,0,0,0,0,0,6,7,10,11],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,6,7,10,11],[(0,1),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,7,11],[(0,1),(1,0),(2,0),(3,-1),(4,0),(5,0)]⟩⟩,
  ⟨10,⟨[0,0,0,0,0,0,6,7,11],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,7,11],[(0,1),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,7,11,14],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,6,7,14],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,6,8,10],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,8,10],[(0,0),(1,1),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,6,8,10,11],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,8,10,11],[(0,0),(1,0),(2,1),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,8,10,11],[(0,0),(1,1),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,6,8,10,11],[(0,0),(1,1),(2,1),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,8,10,11,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,6,8,10,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,8,10,12],[(0,0),(1,1),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,6,8,11],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,6,8,11],[(0,0),(1,0),(2,1),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,6,8,11,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,8,11,12],[(0,0),(1,0),(2,1),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,8,11,13],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,6,8,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,6,8,13],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,6,10,11],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,10,11],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,10,11],[(0,0),(1,1),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,6,10,11,12],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,6,10,11,12],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,10,12],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,11,12],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,6,11,13],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,8,9],[(0,1),(1,0),(2,-1),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,8,9],[(0,1),(1,0),(2,-1),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,8,9],[(0,1),(1,0),(2,1),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,8,9],[(0,1),(1,0),(2,1),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,8,9,10,11,12],[(0,1),(1,1),(2,1),(3,1),(4,1),(5,1)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,7,8,10],[(0,1),(1,1),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,8,10,11],[(0,1),(1,1),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,7,8,10,11],[(0,1),(1,1),(2,1),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,7,8,10,11,12],[(0,1),(1,1),(2,1),(3,1),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,8,10,12],[(0,1),(1,1),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,7,8,10,12],[(0,1),(1,1),(2,1),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,8,11],[(0,1),(1,0),(2,-1),(3,-1),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,7,8,11],[(0,1),(1,0),(2,-1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,7,8,11],[(0,1),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,8,11],[(0,1),(1,0),(2,1),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,8,11,12],[(0,1),(1,0),(2,-1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,8,11,12],[(0,1),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,7,8,12],[(0,1),(1,0),(2,-1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,8,12],[(0,1),(1,0),(2,-1),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,7,8,12],[(0,1),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,8,12],[(0,1),(1,0),(2,1),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,8,15],[(0,1),(1,0),(2,-1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,8,15],[(0,1),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,7,9,10],[(0,1),(1,0),(2,0),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,7,9,10],[(0,1),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,9,10],[(0,1),(1,1),(2,0),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,9,10],[(0,1),(1,1),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,9,10,11],[(0,1),(1,0),(2,0),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,9,10,11],[(0,1),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,7,9,10,11,12],[(0,1),(1,1),(2,0),(3,1),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,9,10,12],[(0,1),(1,0),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,7,9,10,12],[(0,1),(1,1),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,9,11],[(0,1),(1,0),(2,0),(3,-1),(4,-1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,7,9,11],[(0,1),(1,0),(2,0),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,7,9,11],[(0,1),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,9,11],[(0,1),(1,0),(2,0),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,9,11,12],[(0,1),(1,0),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,7,9,11,12],[(0,1),(1,0),(2,0),(3,1),(4,1),(5,1)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,7,9,12],[(0,1),(1,0),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,9,14],[(0,1),(1,0),(2,0),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,9,14],[(0,1),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,10,11],[(0,1),(1,0),(2,0),(3,-1),(4,0),(5,0)]⟩⟩,
  ⟨10,⟨[0,0,0,0,0,0,7,10,11],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,10,11],[(0,1),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,7,10,11],[(0,1),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,10,11],[(0,1),(1,1),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨12,⟨[0,0,0,0,0,0,7,10,11,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,7,10,11,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,7,10,11,12],[(0,1),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨-4,⟨[0,0,0,0,0,0,7,10,11,12],[(0,1),(1,1),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,10,11,12],[(0,1),(1,1),(2,0),(3,1),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,10,11,15],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,7,10,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,10,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,10,12],[(0,1),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,7,10,15],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,10,15],[(0,1),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,11,12],[(0,1),(1,0),(2,0),(3,-1),(4,0),(5,0)]⟩⟩,
  ⟨10,⟨[0,0,0,0,0,0,7,11,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,7,11,12],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,11,12],[(0,1),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,11,12],[(0,1),(1,0),(2,0),(3,1),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,11,12,14],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,7,11,14],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,7,11,15],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,7,12,14],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,12,14],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,7,14],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,7,14,15],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,7,15],[(0,1),(1,0),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,8,9,10],[(0,0),(1,0),(2,1),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,8,9,10],[(0,0),(1,0),(2,1),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,9,10],[(0,0),(1,1),(2,1),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,9,10],[(0,0),(1,1),(2,1),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,9,10,11],[(0,0),(1,0),(2,1),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,8,9,10,11],[(0,0),(1,1),(2,1),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,8,9,10,11,12],[(0,0),(1,1),(2,1),(3,1),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,9,10,12],[(0,0),(1,0),(2,1),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,9,10,12],[(0,0),(1,0),(2,1),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,8,9,11],[(0,0),(1,0),(2,1),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,9,11,12],[(0,0),(1,0),(2,1),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,8,9,11,12],[(0,0),(1,0),(2,1),(3,1),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,9,12],[(0,0),(1,0),(2,1),(3,0),(4,-1),(5,-1)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,8,9,12],[(0,0),(1,0),(2,1),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,8,9,12],[(0,0),(1,0),(2,1),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,9,12],[(0,0),(1,0),(2,1),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,9,13],[(0,0),(1,0),(2,1),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,9,13],[(0,0),(1,0),(2,1),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,8,10,11],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,10,11],[(0,0),(1,0),(2,1),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,10,11],[(0,0),(1,1),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨12,⟨[0,0,0,0,0,0,8,10,11,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,8,10,11,12],[(0,0),(1,0),(2,1),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,8,10,11,12],[(0,0),(1,1),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨-4,⟨[0,0,0,0,0,0,8,10,11,12],[(0,0),(1,1),(2,1),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,10,11,12],[(0,0),(1,1),(2,1),(3,1),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,10,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,-1)]⟩⟩,
  ⟨10,⟨[0,0,0,0,0,0,8,10,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,10,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,8,10,12],[(0,0),(1,1),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,10,12],[(0,0),(1,1),(2,1),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,10,12,15],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,8,10,15],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,10,15],[(0,0),(1,1),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,11,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,-1)]⟩⟩,
  ⟨10,⟨[0,0,0,0,0,0,8,11,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,11,12],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,8,11,12],[(0,0),(1,0),(2,1),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,11,12],[(0,0),(1,0),(2,1),(3,1),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,11,12,13],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,8,11,13],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,11,13],[(0,0),(1,0),(2,1),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,8,12,13],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,8,12,15],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,8,13],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,8,13,15],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,8,15],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨10,⟨[0,0,0,0,0,0,9,10,11],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,9,10,11],[(0,0),(1,0),(2,0),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,10,11],[(0,0),(1,1),(2,0),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,10,11],[(0,0),(1,1),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,10,11],[(0,0),(1,1),(2,0),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨12,⟨[0,0,0,0,0,0,9,10,11,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,9,10,11,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,9,10,11,12],[(0,0),(1,0),(2,0),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨-4,⟨[0,0,0,0,0,0,9,10,11,12],[(0,0),(1,0),(2,0),(3,1),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,10,11,12],[(0,0),(1,1),(2,0),(3,1),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,10,11,13],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨10,⟨[0,0,0,0,0,0,9,10,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,9,10,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,10,12],[(0,0),(1,1),(2,0),(3,0),(4,-1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,10,12],[(0,0),(1,1),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,10,12],[(0,0),(1,1),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,10,12,14],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,9,10,13],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,9,10,14],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,9,11,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,11,12],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,11,12],[(0,0),(1,0),(2,0),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,9,11,13],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,11,13],[(0,0),(1,0),(2,0),(3,1),(4,1),(5,0)]⟩⟩,
  ⟨6,⟨[0,0,0,0,0,0,9,12,14],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,12,14],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,1)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,9,13],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,9,13,14],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,9,14],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)]⟩⟩,
  ⟨8,⟨[0,0,0,0,0,0,10,11,12],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨8,⟨[0,0,0,0,0,0,10,11,12],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,10,11,12],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,1)]⟩⟩,
  ⟨8,⟨[0,0,0,0,0,0,10,11,12],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,10,11,12],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨4,⟨[0,0,0,0,0,0,10,11,12],[(0,0),(1,1),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨-2,⟨[0,0,0,0,0,0,10,11,12],[(0,0),(1,1),(2,0),(3,1),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,10,11,13],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,10,11,15],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,10,12,14],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,10,12,15],[(0,0),(1,1),(2,0),(3,0),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,11,12,13],[(0,0),(1,0),(2,0),(3,1),(4,0),(5,0)]⟩⟩,
  ⟨2,⟨[0,0,0,0,0,0,11,12,14],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)]⟩⟩]
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
theorem starWheelHighGlobal6Bucket00 :
    starRawScalarNormalize (starWheelBucketRows 7 0 starWheelHighGlobalCompact6) =
      starRawScalarNormalize (starWheelBucketRows 7 0 starWheelAngularCanonicalTarget6) := by decide +kernel
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
theorem starWheelHighGlobal6Bucket01 :
    starRawScalarNormalize (starWheelBucketRows 7 1 starWheelHighGlobalCompact6) =
      starRawScalarNormalize (starWheelBucketRows 7 1 starWheelAngularCanonicalTarget6) := by decide +kernel
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
theorem starWheelHighGlobal6Bucket02 :
    starRawScalarNormalize (starWheelBucketRows 7 2 starWheelHighGlobalCompact6) =
      starRawScalarNormalize (starWheelBucketRows 7 2 starWheelAngularCanonicalTarget6) := by decide +kernel
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
theorem starWheelHighGlobal6Bucket03 :
    starRawScalarNormalize (starWheelBucketRows 7 3 starWheelHighGlobalCompact6) =
      starRawScalarNormalize (starWheelBucketRows 7 3 starWheelAngularCanonicalTarget6) := by decide +kernel
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
theorem starWheelHighGlobal6Bucket04 :
    starRawScalarNormalize (starWheelBucketRows 7 4 starWheelHighGlobalCompact6) =
      starRawScalarNormalize (starWheelBucketRows 7 4 starWheelAngularCanonicalTarget6) := by decide +kernel
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
theorem starWheelHighGlobal6Bucket05 :
    starRawScalarNormalize (starWheelBucketRows 7 5 starWheelHighGlobalCompact6) =
      starRawScalarNormalize (starWheelBucketRows 7 5 starWheelAngularCanonicalTarget6) := by decide +kernel
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
theorem starWheelHighGlobal6Bucket06 :
    starRawScalarNormalize (starWheelBucketRows 7 6 starWheelHighGlobalCompact6) =
      starRawScalarNormalize (starWheelBucketRows 7 6 starWheelAngularCanonicalTarget6) := by decide +kernel
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
theorem starWheelHighGlobal6Bucket07 :
    starRawScalarNormalize (starWheelBucketRows 7 7 starWheelHighGlobalCompact6) =
      starRawScalarNormalize (starWheelBucketRows 7 7 starWheelAngularCanonicalTarget6) := by decide +kernel
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
theorem starWheelHighGlobal6BucketComplete (i : Fin 8) :
    starRawScalarNormalize (starWheelBucketRows 7 i starWheelHighGlobalCompact6) =
      starRawScalarNormalize (starWheelBucketRows 7 i starWheelAngularCanonicalTarget6) := by
  fin_cases i
  · exact starWheelHighGlobal6Bucket00
  · exact starWheelHighGlobal6Bucket01
  · exact starWheelHighGlobal6Bucket02
  · exact starWheelHighGlobal6Bucket03
  · exact starWheelHighGlobal6Bucket04
  · exact starWheelHighGlobal6Bucket05
  · exact starWheelHighGlobal6Bucket06
  · exact starWheelHighGlobal6Bucket07
theorem starWheelHighGlobalCompact6_gap_eq (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
    starRawGap v θ starWheelHighGlobalCompact6=starRawGap v θ starWheelAngularCanonicalTarget6 :=
  starWheelGap_bucket_eq v θ 7 _ _ starWheelHighGlobal6BucketComplete
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
def starWheelAngularUnused6 : List StarTermRow := [(1,[0,0,0,0,0,0,11,12,14],[(5,1)]),
  (1,[0,0,0,0,0,0,10,12,14],[(5,1)]),
  (1,[0,0,0,0,0,0,5,12,14],[(5,1)]),
  (1,[0,0,0,0,0,0,5,11,12],[(5,1)]),
  (3,[0,0,0,0,0,0,5,10,12],[(5,1)]),
  (2,[0,0,0,0,0,0,5,10,11,12],[(5,1)]),
  (1,[0,0,0,0,0,0,4,11,12],[(5,1)]),
  (2,[0,0,0,0,0,0,4,10,11,12],[(5,1)]),
  (1,[0,0,0,0,0,0,4,5,12],[(5,1)]),
  (2,[0,0,0,0,0,0,4,5,10,12],[(5,1)]),
  (1,[0,0,0,0,0,0,3,10,12],[(5,1)]),
  (2,[0,0,0,0,0,0,3,10,11,12],[(5,1)]),
  (1,[0,0,0,0,0,0,3,5,12],[(5,1)]),
  (1,[0,0,0,0,0,0,3,5,11,12],[(5,1)]),
  (1,[0,0,0,0,0,0,3,5,10,12],[(5,1)]),
  (1,[0,0,0,0,0,0,2,12,14],[(5,1)]),
  (3,[0,0,0,0,0,0,2,11,12],[(5,1)]),
  (1,[0,0,0,0,0,0,2,10,12],[(5,1)]),
  (2,[0,0,0,0,0,0,2,10,11,12],[(5,1)]),
  (2,[0,0,0,0,0,0,2,5,12],[(5,1)]),
  (1,[0,0,0,0,0,0,2,5,11,12],[(5,1)]),
  (1,[0,0,0,0,0,0,2,5,10,12],[(5,1)]),
  (1,[0,0,0,0,0,0,2,4,12],[(5,1)]),
  (1,[0,0,0,0,0,0,2,4,11,12],[(5,1)]),
  (1,[0,0,0,0,0,0,2,4,10,12],[(5,1)]),
  (1,[0,0,0,0,0,0,2,4,5,12],[(5,1)]),
  (1,[0,0,0,0,0,0,2,3,12],[(5,1)]),
  (2,[0,0,0,0,0,0,2,3,11,12],[(5,1)]),
  (1,[0,0,0,0,0,0,2,3,5,12],[(5,1)]),
  (2,[0,0,0,0,0,0,9,14],[(4,1)]),
  (2,[0,0,0,0,0,0,9,13],[(4,1)]),
  (1,[0,0,0,0,0,0,9,13,14],[(4,1)]),
  (3,[0,0,0,0,0,0,9,12,14],[(4,1)]),
  (3,[0,0,0,0,0,0,9,11,13],[(4,1)]),
  (3,[0,0,0,0,0,0,9,10,14],[(4,1)]),
  (3,[0,0,0,0,0,0,9,10,13],[(4,1)]),
  (5,[0,0,0,0,0,0,9,10,12],[(4,1)]),
  (1,[0,0,0,0,0,0,9,10,12,14],[(4,1)]),
  (5,[0,0,0,0,0,0,9,10,11],[(4,1)]),
  (1,[0,0,0,0,0,0,9,10,11,13],[(4,1)]),
  (6,[0,0,0,0,0,0,9,10,11,12],[(4,1)]),
  (3,[0,0,0,0,0,0,4,9,13],[(4,1)]),
  (3,[0,0,0,0,0,0,4,9,12],[(4,1)]),
  (5,[0,0,0,0,0,0,4,9,10],[(4,1)]),
  (1,[0,0,0,0,0,0,4,9,10,13],[(4,1)]),
  (6,[0,0,0,0,0,0,4,9,10,12],[(4,1)]),
  (3,[0,0,0,0,0,0,3,9,13],[(4,1)]),
  (3,[0,0,0,0,0,0,3,9,12],[(4,1)]),
  (2,[0,0,0,0,0,0,3,9,11],[(4,1)]),
  (1,[0,0,0,0,0,0,3,9,11,13],[(4,1)]),
  (3,[0,0,0,0,0,0,3,9,11,12],[(4,1)]),
  (3,[0,0,0,0,0,0,3,9,10],[(4,1)]),
  (3,[0,0,0,0,0,0,3,9,10,12],[(4,1)]),
  (3,[0,0,0,0,0,0,3,9,10,11],[(4,1)]),
  (1,[0,0,0,0,0,0,3,9,10,11,12],[(4,1)]),
  (3,[0,0,0,0,0,0,2,9,14],[(4,1)]),
  (2,[0,0,0,0,0,0,2,9,12],[(4,1)]),
  (1,[0,0,0,0,0,0,2,9,12,14],[(4,1)]),
  (3,[0,0,0,0,0,0,2,9,11,12],[(4,1)]),
  (3,[0,0,0,0,0,0,2,9,10],[(4,1)]),
  (3,[0,0,0,0,0,0,2,9,10,12],[(4,1)]),
  (3,[0,0,0,0,0,0,2,9,10,11],[(4,1)]),
  (1,[0,0,0,0,0,0,2,9,10,11,12],[(4,1)]),
  (3,[0,0,0,0,0,0,2,4,9],[(4,1)]),
  (3,[0,0,0,0,0,0,2,4,9,12],[(4,1)]),
  (3,[0,0,0,0,0,0,2,4,9,10],[(4,1)]),
  (1,[0,0,0,0,0,0,2,4,9,10,12],[(4,1)]),
  (3,[0,0,0,0,0,0,2,3,9],[(4,1)]),
  (3,[0,0,0,0,0,0,2,3,9,12],[(4,1)]),
  (3,[0,0,0,0,0,0,2,3,9,11],[(4,1)]),
  (1,[0,0,0,0,0,0,2,3,9,11,12],[(4,1)]),
  (3,[0,0,0,0,0,0,1,9,14],[(4,1)]),
  (3,[0,0,0,0,0,0,1,9,11],[(4,1)]),
  (5,[0,0,0,0,0,0,1,9,10],[(4,1)]),
  (1,[0,0,0,0,0,0,1,9,10,14],[(4,1)]),
  (6,[0,0,0,0,0,0,1,9,10,11],[(4,1)]),
  (3,[0,0,0,0,0,0,1,4,9],[(4,1)]),
  (6,[0,0,0,0,0,0,1,4,9,10],[(4,1)]),
  (3,[0,0,0,0,0,0,1,3,9],[(4,1)]),
  (3,[0,0,0,0,0,0,1,3,9,11],[(4,1)]),
  (3,[0,0,0,0,0,0,1,3,9,10],[(4,1)]),
  (1,[0,0,0,0,0,0,1,3,9,10,11],[(4,1)]),
  (1,[0,0,0,0,0,0,9,12,14],[(4,1),(5,1)]),
  (3,[0,0,0,0,0,0,9,10,12],[(4,1),(5,1)]),
  (2,[0,0,0,0,0,0,9,10,11,12],[(4,1),(5,1)]),
  (1,[0,0,0,0,0,0,4,9,12],[(4,1),(5,1)]),
  (2,[0,0,0,0,0,0,4,9,10,12],[(4,1),(5,1)]),
  (1,[0,0,0,0,0,0,3,9,10,12],[(4,1),(5,1)]),
  (2,[0,0,0,0,0,0,2,9,12],[(4,1),(5,1)]),
  (1,[0,0,0,0,0,0,2,9,11,12],[(4,1),(5,1)]),
  (1,[0,0,0,0,0,0,2,9,10,12],[(4,1),(5,1)]),
  (1,[0,0,0,0,0,0,2,4,9,12],[(4,1),(5,1)]),
  (1,[0,0,0,0,0,0,2,3,9,12],[(4,1),(5,1)]),
  (1,[0,0,0,0,0,0,11,12,13],[(3,1)]),
  (1,[0,0,0,0,0,0,10,11,13],[(3,1)]),
  (4,[0,0,0,0,0,0,10,11,12],[(3,1)]),
  (1,[0,0,0,0,0,0,6,11,13],[(3,1)]),
  (1,[0,0,0,0,0,0,6,11,12],[(3,1)]),
  (2,[0,0,0,0,0,0,6,10,11,12],[(3,1)]),
  (1,[0,0,0,0,0,0,3,11,13],[(3,1)]),
  (1,[0,0,0,0,0,0,3,10,11],[(3,1)]),
  (2,[0,0,0,0,0,0,3,10,11,12],[(3,1)]),
  (2,[0,0,0,0,0,0,3,6,11],[(3,1)]),
  (1,[0,0,0,0,0,0,3,6,11,12],[(3,1)]),
  (1,[0,0,0,0,0,0,3,6,10,11],[(3,1)]),
  (1,[0,0,0,0,0,0,2,11,12],[(3,1)]),
  (1,[0,0,0,0,0,0,2,10,11],[(3,1)]),
  (2,[0,0,0,0,0,0,2,10,11,12],[(3,1)]),
  (1,[0,0,0,0,0,0,2,6,11],[(3,1)]),
  (1,[0,0,0,0,0,0,2,6,11,12],[(3,1)]),
  (1,[0,0,0,0,0,0,2,6,10,11],[(3,1)]),
  (1,[0,0,0,0,0,0,2,3,11],[(3,1)]),
  (2,[0,0,0,0,0,0,2,3,11,12],[(3,1)]),
  (1,[0,0,0,0,0,0,2,3,6,11],[(3,1)]),
  (1,[0,0,0,0,0,0,1,11,12],[(3,1)]),
  (2,[0,0,0,0,0,0,1,10,11,12],[(3,1)]),
  (1,[0,0,0,0,0,0,1,6,11],[(3,1)]),
  (2,[0,0,0,0,0,0,1,6,10,11],[(3,1)]),
  (1,[0,0,0,0,0,0,1,3,11],[(3,1)]),
  (1,[0,0,0,0,0,0,1,3,11,12],[(3,1)]),
  (1,[0,0,0,0,0,0,1,3,10,11],[(3,1)]),
  (1,[0,0,0,0,0,0,1,3,6,11],[(3,1)]),
  (1,[0,0,0,0,0,0,3,11,12],[(3,1),(5,1)]),
  (1,[0,0,0,0,0,0,9,11,13],[(3,1),(4,1)]),
  (2,[0,0,0,0,0,0,9,10,11,12],[(3,1),(4,1)]),
  (1,[0,0,0,0,0,0,3,9,11,12],[(3,1),(4,1)]),
  (1,[0,0,0,0,0,0,3,9,10,11],[(3,1),(4,1)]),
  (1,[0,0,0,0,0,0,2,9,11],[(3,1),(4,1)]),
  (1,[0,0,0,0,0,0,2,9,11,12],[(3,1),(4,1)]),
  (1,[0,0,0,0,0,0,2,9,10,11],[(3,1),(4,1)]),
  (1,[0,0,0,0,0,0,2,3,9,11],[(3,1),(4,1)]),
  (1,[0,0,0,0,0,0,1,9,11],[(3,1),(4,1)]),
  (2,[0,0,0,0,0,0,1,9,10,11],[(3,1),(4,1)]),
  (1,[0,0,0,0,0,0,1,3,9,11],[(3,1),(4,1)]),
  (1,[0,0,0,0,0,0,8,9,12],[(2,1),(4,-1),(5,-1)]),
  (1,[0,0,0,0,0,0,8,9,13],[(2,1),(4,-1)]),
  (2,[0,0,0,0,0,0,8,9,12],[(2,1),(4,-1)]),
  (2,[0,0,0,0,0,0,8,9,10],[(2,1),(4,-1)]),
  (1,[0,0,0,0,0,0,8,9,10,12],[(2,1),(4,-1)]),
  (2,[0,0,0,0,0,0,2,8,9],[(2,1),(4,-1)]),
  (1,[0,0,0,0,0,0,2,8,9,12],[(2,1),(4,-1)]),
  (2,[0,0,0,0,0,0,1,8,9],[(2,1),(4,-1)]),
  (1,[0,0,0,0,0,0,1,8,9,10],[(2,1),(4,-1)]),
  (1,[0,0,0,0,0,0,8,11,12],[(2,1),(5,-1)]),
  (1,[0,0,0,0,0,0,8,10,12],[(2,1),(5,-1)]),
  (1,[0,0,0,0,0,0,5,8,12],[(2,1),(5,-1)]),
  (1,[0,0,0,0,0,0,2,8,12],[(2,1),(5,-1)]),
  (2,[0,0,0,0,0,0,8,15],[(2,1)]),
  (2,[0,0,0,0,0,0,8,13],[(2,1)]),
  (1,[0,0,0,0,0,0,8,13,15],[(2,1)]),
  (3,[0,0,0,0,0,0,8,12,15],[(2,1)]),
  (3,[0,0,0,0,0,0,8,12,13],[(2,1)]),
  (3,[0,0,0,0,0,0,8,11,13],[(2,1)]),
  (5,[0,0,0,0,0,0,8,11,12],[(2,1)]),
  (1,[0,0,0,0,0,0,8,11,12,13],[(2,1)]),
  (3,[0,0,0,0,0,0,8,10,15],[(2,1)]),
  (5,[0,0,0,0,0,0,8,10,12],[(2,1)]),
  (1,[0,0,0,0,0,0,8,10,12,15],[(2,1)]),
  (3,[0,0,0,0,0,0,6,8,13],[(2,1)]),
  (3,[0,0,0,0,0,0,6,8,12],[(2,1)]),
  (2,[0,0,0,0,0,0,6,8,11],[(2,1)]),
  (1,[0,0,0,0,0,0,6,8,11,13],[(2,1)]),
  (3,[0,0,0,0,0,0,6,8,11,12],[(2,1)]),
  (3,[0,0,0,0,0,0,6,8,10,12],[(2,1)]),
  (3,[0,0,0,0,0,0,6,8,10,11],[(2,1)]),
  (1,[0,0,0,0,0,0,6,8,10,11,12],[(2,1)]),
  (3,[0,0,0,0,0,0,5,8,13],[(2,1)]),
  (5,[0,0,0,0,0,0,5,8,12],[(2,1)]),
  (1,[0,0,0,0,0,0,5,8,12,13],[(2,1)]),
  (3,[0,0,0,0,0,0,5,8,10],[(2,1)]),
  (6,[0,0,0,0,0,0,5,8,10,12],[(2,1)]),
  (3,[0,0,0,0,0,0,2,8,15],[(2,1)]),
  (5,[0,0,0,0,0,0,2,8,12],[(2,1)]),
  (1,[0,0,0,0,0,0,2,8,12,15],[(2,1)]),
  (3,[0,0,0,0,0,0,2,8,11],[(2,1)]),
  (6,[0,0,0,0,0,0,2,8,11,12],[(2,1)]),
  (3,[0,0,0,0,0,0,2,6,8],[(2,1)]),
  (3,[0,0,0,0,0,0,2,6,8,12],[(2,1)]),
  (3,[0,0,0,0,0,0,2,6,8,11],[(2,1)]),
  (1,[0,0,0,0,0,0,2,6,8,11,12],[(2,1)]),
  (3,[0,0,0,0,0,0,2,5,8],[(2,1)]),
  (6,[0,0,0,0,0,0,2,5,8,12],[(2,1)]),
  (3,[0,0,0,0,0,0,1,8,15],[(2,1)]),
  (3,[0,0,0,0,0,0,1,8,12],[(2,1)]),
  (3,[0,0,0,0,0,0,1,8,11],[(2,1)]),
  (3,[0,0,0,0,0,0,1,8,11,12],[(2,1)]),
  (1,[0,0,0,0,0,0,1,8,10,15],[(2,1)]),
  (3,[0,0,0,0,0,0,1,8,10,12],[(2,1)]),
  (3,[0,0,0,0,0,0,1,8,10,11],[(2,1)]),
  (1,[0,0,0,0,0,0,1,8,10,11,12],[(2,1)]),
  (3,[0,0,0,0,0,0,1,6,8],[(2,1)]),
  (3,[0,0,0,0,0,0,1,6,8,11],[(2,1)]),
  (3,[0,0,0,0,0,0,1,6,8,10],[(2,1)]),
  (1,[0,0,0,0,0,0,1,6,8,10,11],[(2,1)]),
  (3,[0,0,0,0,0,0,1,5,8],[(2,1)]),
  (3,[0,0,0,0,0,0,1,5,8,12],[(2,1)]),
  (3,[0,0,0,0,0,0,1,5,8,10],[(2,1)]),
  (1,[0,0,0,0,0,0,1,5,8,10,12],[(2,1)]),
  (1,[0,0,0,0,0,0,8,10,12],[(2,1),(5,1)]),
  (1,[0,0,0,0,0,0,5,8,12],[(2,1),(5,1)]),
  (1,[0,0,0,0,0,0,2,8,12],[(2,1),(5,1)]),
  (1,[0,0,0,0,0,0,8,9,13],[(2,1),(4,1)]),
  (2,[0,0,0,0,0,0,8,9,12],[(2,1),(4,1)]),
  (2,[0,0,0,0,0,0,8,9,10],[(2,1),(4,1)]),
  (1,[0,0,0,0,0,0,8,9,10,12],[(2,1),(4,1)]),
  (2,[0,0,0,0,0,0,2,8,9],[(2,1),(4,1)]),
  (1,[0,0,0,0,0,0,2,8,9,12],[(2,1),(4,1)]),
  (2,[0,0,0,0,0,0,1,8,9],[(2,1),(4,1)]),
  (1,[0,0,0,0,0,0,1,8,9,10],[(2,1),(4,1)]),
  (1,[0,0,0,0,0,0,8,9,12],[(2,1),(4,1),(5,1)]),
  (1,[0,0,0,0,0,0,8,11,13],[(2,1),(3,1)]),
  (3,[0,0,0,0,0,0,8,11,12],[(2,1),(3,1)]),
  (2,[0,0,0,0,0,0,6,8,11],[(2,1),(3,1)]),
  (1,[0,0,0,0,0,0,6,8,11,12],[(2,1),(3,1)]),
  (1,[0,0,0,0,0,0,6,8,10,11],[(2,1),(3,1)]),
  (1,[0,0,0,0,0,0,2,8,11],[(2,1),(3,1)]),
  (2,[0,0,0,0,0,0,2,8,11,12],[(2,1),(3,1)]),
  (1,[0,0,0,0,0,0,2,6,8,11],[(2,1),(3,1)]),
  (1,[0,0,0,0,0,0,1,8,11],[(2,1),(3,1)]),
  (1,[0,0,0,0,0,0,1,8,11,12],[(2,1),(3,1)]),
  (1,[0,0,0,0,0,0,1,6,8,11],[(2,1),(3,1)]),
  (2,[0,0,0,0,0,0,8,9,11],[(2,1),(3,1),(4,1)]),
  (1,[0,0,0,0,0,0,8,9,11,12],[(2,1),(3,1),(4,1)]),
  (1,[0,0,0,0,0,0,8,9,10,11],[(2,1),(3,1),(4,1)]),
  (1,[0,0,0,0,0,0,2,8,9,11],[(2,1),(3,1),(4,1)]),
  (1,[0,0,0,0,0,0,1,8,9,11],[(2,1),(3,1),(4,1)]),
  (1,[0,0,0,0,0,0,9,10,12],[(1,1),(4,-1)]),
  (1,[0,0,0,0,0,0,9,10,11],[(1,1),(4,-1)]),
  (1,[0,0,0,0,0,0,4,9,10],[(1,1),(4,-1)]),
  (1,[0,0,0,0,0,0,1,9,10],[(1,1),(4,-1)]),
  (1,[0,0,0,0,0,0,10,12,15],[(1,1)]),
  (1,[0,0,0,0,0,0,10,11,15],[(1,1)]),
  (1,[0,0,0,0,0,0,6,10,12],[(1,1)]),
  (1,[0,0,0,0,0,0,6,10,11],[(1,1)]),
  (2,[0,0,0,0,0,0,6,10,11,12],[(1,1)]),
  (1,[0,0,0,0,0,0,5,10,11],[(1,1)]),
  (2,[0,0,0,0,0,0,5,10,11,12],[(1,1)]),
  (1,[0,0,0,0,0,0,4,10,15],[(1,1)]),
  (3,[0,0,0,0,0,0,4,10,12],[(1,1)]),
  (1,[0,0,0,0,0,0,4,10,11],[(1,1)]),
  (2,[0,0,0,0,0,0,4,10,11,12],[(1,1)]),
  (1,[0,0,0,0,0,0,4,6,10],[(1,1)]),
  (1,[0,0,0,0,0,0,4,6,10,12],[(1,1)]),
  (1,[0,0,0,0,0,0,4,6,10,11],[(1,1)]),
  (1,[0,0,0,0,0,0,4,5,10],[(1,1)]),
  (2,[0,0,0,0,0,0,4,5,10,12],[(1,1)]),
  (1,[0,0,0,0,0,0,1,10,15],[(1,1)]),
  (1,[0,0,0,0,0,0,1,10,12],[(1,1)]),
  (2,[0,0,0,0,0,0,1,10,11,12],[(1,1)]),
  (1,[0,0,0,0,0,0,1,6,10],[(1,1)]),
  (2,[0,0,0,0,0,0,1,6,10,11],[(1,1)]),
  (1,[0,0,0,0,0,0,1,5,10],[(1,1)]),
  (1,[0,0,0,0,0,0,1,5,10,12],[(1,1)]),
  (1,[0,0,0,0,0,0,1,5,10,11],[(1,1)]),
  (2,[0,0,0,0,0,0,1,4,10],[(1,1)]),
  (1,[0,0,0,0,0,0,1,4,10,12],[(1,1)]),
  (1,[0,0,0,0,0,0,1,4,10,11],[(1,1)]),
  (1,[0,0,0,0,0,0,1,4,6,10],[(1,1)]),
  (1,[0,0,0,0,0,0,1,4,5,10],[(1,1)]),
  (1,[0,0,0,0,0,0,4,10,12],[(1,1),(5,1)]),
  (1,[0,0,0,0,0,0,4,9,10],[(1,1),(4,1)]),
  (1,[0,0,0,0,0,0,1,9,10],[(1,1),(4,1)]),
  (1,[0,0,0,0,0,0,8,9,10],[(1,1),(2,1),(4,-1)]),
  (1,[0,0,0,0,0,0,8,10,15],[(1,1),(2,1)]),
  (1,[0,0,0,0,0,0,8,10,11],[(1,1),(2,1)]),
  (2,[0,0,0,0,0,0,8,10,11,12],[(1,1),(2,1)]),
  (1,[0,0,0,0,0,0,6,8,10],[(1,1),(2,1)]),
  (1,[0,0,0,0,0,0,6,8,10,12],[(1,1),(2,1)]),
  (1,[0,0,0,0,0,0,5,8,10],[(1,1),(2,1)]),
  (2,[0,0,0,0,0,0,5,8,10,12],[(1,1),(2,1)]),
  (1,[0,0,0,0,0,0,1,8,10,12],[(1,1),(2,1)]),
  (1,[0,0,0,0,0,0,1,8,10,11],[(1,1),(2,1)]),
  (1,[0,0,0,0,0,0,1,6,8,10],[(1,1),(2,1)]),
  (1,[0,0,0,0,0,0,1,5,8,10],[(1,1),(2,1)]),
  (1,[0,0,0,0,0,0,7,8,11],[(0,1),(2,-1),(3,-1)]),
  (1,[0,0,0,0,0,0,7,8,9],[(0,1),(2,-1),(4,-1)]),
  (1,[0,0,0,0,0,0,7,8,15],[(0,1),(2,-1)]),
  (2,[0,0,0,0,0,0,7,8,12],[(0,1),(2,-1)]),
  (2,[0,0,0,0,0,0,7,8,11],[(0,1),(2,-1)]),
  (1,[0,0,0,0,0,0,7,8,11,12],[(0,1),(2,-1)]),
  (2,[0,0,0,0,0,0,6,7,8],[(0,1),(2,-1)]),
  (1,[0,0,0,0,0,0,6,7,8,11],[(0,1),(2,-1)]),
  (2,[0,0,0,0,0,0,5,7,8],[(0,1),(2,-1)]),
  (1,[0,0,0,0,0,0,5,7,8,12],[(0,1),(2,-1)]),
  (1,[0,0,0,0,0,0,7,8,12],[(0,1),(2,-1),(5,1)]),
  (1,[0,0,0,0,0,0,7,8,9],[(0,1),(2,-1),(4,1)]),
  (1,[0,0,0,0,0,0,7,9,11],[(0,1),(3,-1),(4,-1)]),
  (1,[0,0,0,0,0,0,7,11,12],[(0,1),(3,-1)]),
  (1,[0,0,0,0,0,0,7,10,11],[(0,1),(3,-1)]),
  (1,[0,0,0,0,0,0,6,7,11],[(0,1),(3,-1)]),
  (1,[0,0,0,0,0,0,3,7,11],[(0,1),(3,-1)]),
  (1,[0,0,0,0,0,0,7,9,14],[(0,1),(4,-1)]),
  (2,[0,0,0,0,0,0,7,9,11],[(0,1),(4,-1)]),
  (2,[0,0,0,0,0,0,7,9,10],[(0,1),(4,-1)]),
  (1,[0,0,0,0,0,0,7,9,10,11],[(0,1),(4,-1)]),
  (2,[0,0,0,0,0,0,4,7,9],[(0,1),(4,-1)]),
  (1,[0,0,0,0,0,0,4,7,9,10],[(0,1),(4,-1)]),
  (2,[0,0,0,0,0,0,3,7,9],[(0,1),(4,-1)]),
  (1,[0,0,0,0,0,0,3,7,9,11],[(0,1),(4,-1)]),
  (2,[0,0,0,0,0,0,7,15],[(0,1)]),
  (2,[0,0,0,0,0,0,7,14],[(0,1)]),
  (1,[0,0,0,0,0,0,7,14,15],[(0,1)]),
  (3,[0,0,0,0,0,0,7,12,14],[(0,1)]),
  (3,[0,0,0,0,0,0,7,11,15],[(0,1)]),
  (3,[0,0,0,0,0,0,7,11,14],[(0,1)]),
  (5,[0,0,0,0,0,0,7,11,12],[(0,1)]),
  (1,[0,0,0,0,0,0,7,11,12,14],[(0,1)]),
  (3,[0,0,0,0,0,0,7,10,15],[(0,1)]),
  (1,[0,0,0,0,0,0,7,10,11,15],[(0,1)]),
  (3,[0,0,0,0,0,0,6,7,14],[(0,1)]),
  (5,[0,0,0,0,0,0,6,7,11],[(0,1)]),
  (1,[0,0,0,0,0,0,6,7,11,14],[(0,1)]),
  (3,[0,0,0,0,0,0,6,7,10],[(0,1)]),
  (6,[0,0,0,0,0,0,6,7,10,11],[(0,1)]),
  (3,[0,0,0,0,0,0,5,7,14],[(0,1)]),
  (1,[0,0,0,0,0,0,5,7,12,14],[(0,1)]),
  (3,[0,0,0,0,0,0,5,7,11],[(0,1)]),
  (3,[0,0,0,0,0,0,5,7,11,12],[(0,1)]),
  (3,[0,0,0,0,0,0,5,7,10],[(0,1)]),
  (3,[0,0,0,0,0,0,5,7,10,12],[(0,1)]),
  (3,[0,0,0,0,0,0,5,7,10,11],[(0,1)]),
  (1,[0,0,0,0,0,0,5,7,10,11,12],[(0,1)]),
  (3,[0,0,0,0,0,0,4,7,15],[(0,1)]),
  (3,[0,0,0,0,0,0,4,7,12],[(0,1)]),
  (3,[0,0,0,0,0,0,4,7,11],[(0,1)]),
  (3,[0,0,0,0,0,0,4,7,11,12],[(0,1)]),
  (2,[0,0,0,0,0,0,4,7,10],[(0,1)]),
  (1,[0,0,0,0,0,0,4,7,10,15],[(0,1)]),
  (3,[0,0,0,0,0,0,4,7,10,12],[(0,1)]),
  (3,[0,0,0,0,0,0,4,7,10,11],[(0,1)]),
  (1,[0,0,0,0,0,0,4,7,10,11,12],[(0,1)]),
  (3,[0,0,0,0,0,0,4,6,7],[(0,1)]),
  (3,[0,0,0,0,0,0,4,6,7,11],[(0,1)]),
  (3,[0,0,0,0,0,0,4,6,7,10],[(0,1)]),
  (1,[0,0,0,0,0,0,4,6,7,10,11],[(0,1)]),
  (3,[0,0,0,0,0,0,4,5,7],[(0,1)]),
  (3,[0,0,0,0,0,0,4,5,7,12],[(0,1)]),
  (3,[0,0,0,0,0,0,4,5,7,10],[(0,1)]),
  (1,[0,0,0,0,0,0,4,5,7,10,12],[(0,1)]),
  (3,[0,0,0,0,0,0,3,7,15],[(0,1)]),
  (3,[0,0,0,0,0,0,3,7,12],[(0,1)]),
  (5,[0,0,0,0,0,0,3,7,11],[(0,1)]),
  (1,[0,0,0,0,0,0,3,7,11,15],[(0,1)]),
  (6,[0,0,0,0,0,0,3,7,11,12],[(0,1)]),
  (3,[0,0,0,0,0,0,3,6,7],[(0,1)]),
  (6,[0,0,0,0,0,0,3,6,7,11],[(0,1)]),
  (3,[0,0,0,0,0,0,3,5,7],[(0,1)]),
  (3,[0,0,0,0,0,0,3,5,7,12],[(0,1)]),
  (3,[0,0,0,0,0,0,3,5,7,11],[(0,1)]),
  (1,[0,0,0,0,0,0,3,5,7,11,12],[(0,1)]),
  (1,[0,0,0,0,0,0,7,12,14],[(0,1),(5,1)]),
  (3,[0,0,0,0,0,0,7,11,12],[(0,1),(5,1)]),
  (2,[0,0,0,0,0,0,7,10,11,12],[(0,1),(5,1)]),
  (1,[0,0,0,0,0,0,5,7,11,12],[(0,1),(5,1)]),
  (1,[0,0,0,0,0,0,4,7,12],[(0,1),(5,1)]),
  (1,[0,0,0,0,0,0,4,7,11,12],[(0,1),(5,1)]),
  (1,[0,0,0,0,0,0,4,7,10,12],[(0,1),(5,1)]),
  (1,[0,0,0,0,0,0,4,5,7,12],[(0,1),(5,1)]),
  (1,[0,0,0,0,0,0,3,7,12],[(0,1),(5,1)]),
  (2,[0,0,0,0,0,0,3,7,11,12],[(0,1),(5,1)]),
  (1,[0,0,0,0,0,0,3,5,7,12],[(0,1),(5,1)]),
  (1,[0,0,0,0,0,0,7,9,14],[(0,1),(4,1)]),
  (2,[0,0,0,0,0,0,7,9,11],[(0,1),(4,1)]),
  (2,[0,0,0,0,0,0,7,9,10],[(0,1),(4,1)]),
  (1,[0,0,0,0,0,0,7,9,10,11],[(0,1),(4,1)]),
  (2,[0,0,0,0,0,0,4,7,9],[(0,1),(4,1)]),
  (1,[0,0,0,0,0,0,4,7,9,10],[(0,1),(4,1)]),
  (2,[0,0,0,0,0,0,3,7,9],[(0,1),(4,1)]),
  (1,[0,0,0,0,0,0,3,7,9,11],[(0,1),(4,1)]),
  (2,[0,0,0,0,0,0,7,9,12],[(0,1),(4,1),(5,1)]),
  (1,[0,0,0,0,0,0,7,9,11,12],[(0,1),(4,1),(5,1)]),
  (1,[0,0,0,0,0,0,4,7,9,12],[(0,1),(4,1),(5,1)]),
  (1,[0,0,0,0,0,0,3,7,9,12],[(0,1),(4,1),(5,1)]),
  (1,[0,0,0,0,0,0,7,10,11],[(0,1),(3,1)]),
  (1,[0,0,0,0,0,0,6,7,11],[(0,1),(3,1)]),
  (1,[0,0,0,0,0,0,3,7,11],[(0,1),(3,1)]),
  (1,[0,0,0,0,0,0,7,9,11],[(0,1),(3,1),(4,1)]),
  (1,[0,0,0,0,0,0,7,8,9],[(0,1),(2,1),(4,-1)]),
  (1,[0,0,0,0,0,0,7,8,15],[(0,1),(2,1)]),
  (2,[0,0,0,0,0,0,7,8,12],[(0,1),(2,1)]),
  (2,[0,0,0,0,0,0,7,8,11],[(0,1),(2,1)]),
  (1,[0,0,0,0,0,0,7,8,11,12],[(0,1),(2,1)]),
  (2,[0,0,0,0,0,0,6,7,8],[(0,1),(2,1)]),
  (1,[0,0,0,0,0,0,6,7,8,11],[(0,1),(2,1)]),
  (2,[0,0,0,0,0,0,5,7,8],[(0,1),(2,1)]),
  (1,[0,0,0,0,0,0,5,7,8,12],[(0,1),(2,1)]),
  (1,[0,0,0,0,0,0,7,8,12],[(0,1),(2,1),(5,1)]),
  (1,[0,0,0,0,0,0,7,8,9],[(0,1),(2,1),(4,1)]),
  (1,[0,0,0,0,0,0,7,8,11],[(0,1),(2,1),(3,1)]),
  (1,[0,0,0,0,0,0,7,9,10],[(0,1),(1,1),(4,-1)]),
  (1,[0,0,0,0,0,0,7,10,15],[(0,1),(1,1)]),
  (1,[0,0,0,0,0,0,7,10,12],[(0,1),(1,1)]),
  (2,[0,0,0,0,0,0,7,10,11,12],[(0,1),(1,1)]),
  (1,[0,0,0,0,0,0,6,7,10],[(0,1),(1,1)]),
  (2,[0,0,0,0,0,0,6,7,10,11],[(0,1),(1,1)]),
  (1,[0,0,0,0,0,0,5,7,10],[(0,1),(1,1)]),
  (1,[0,0,0,0,0,0,5,7,10,12],[(0,1),(1,1)]),
  (1,[0,0,0,0,0,0,5,7,10,11],[(0,1),(1,1)]),
  (1,[0,0,0,0,0,0,4,7,10,12],[(0,1),(1,1)]),
  (1,[0,0,0,0,0,0,4,7,10,11],[(0,1),(1,1)]),
  (1,[0,0,0,0,0,0,4,6,7,10],[(0,1),(1,1)]),
  (1,[0,0,0,0,0,0,4,5,7,10],[(0,1),(1,1)]),
  (1,[0,0,0,0,0,0,7,9,10],[(0,1),(1,1),(4,1)]),
  (1,[0,0,0,0,0,0,7,10,11,12],[(0,1),(1,1),(3,1),(5,1)]),
  (2,[0,0,0,0,0,0,7,8,10],[(0,1),(1,1),(2,1)]),
  (1,[0,0,0,0,0,0,7,8,10,12],[(0,1),(1,1),(2,1)]),
  (1,[0,0,0,0,0,0,7,8,10,11],[(0,1),(1,1),(2,1)]),
  (1,[0,0,0,0,0,0,6,7,8,10],[(0,1),(1,1),(2,1)]),
  (1,[0,0,0,0,0,0,5,7,8,10],[(0,1),(1,1),(2,1)]),
  (1,[0,0,0,0,0,0,7,8,9,10,11,12],[(0,1),(1,1),(2,1),(3,1),(4,1),(5,1)])]
def starWheelAngularPos6 : List StarTermRow := starComponentPos01++starComponentPos02++starComponentPos03++starComponentPos10++starComponentPos11++starComponentPos19++starComponentPos20++starComponentPos21++starComponentPos25++starComponentPos30++starWheelAngularUnused6
def starWheelAngularNeg6 : List StarTermRow := starComponentNeg01++starComponentNeg02++starComponentNeg03++starComponentNeg10++starComponentNeg11++starComponentNeg19++starComponentNeg20++starComponentNeg21++starComponentNeg25++starComponentNeg30
theorem starWheelAngularBudget6 (d : StarScalarData) (θ : Fin 6→ℝ) :
 0≤ starTermsSum d θ starWheelAngularPos6-starTermsSum d θ starWheelAngularNeg6 := by
  unfold starWheelAngularPos6 starWheelAngularNeg6
  simp only [starTermsSum_append]
  have H1 := star_component_01 d θ
  have H2 := star_component_02 d θ
  have H3 := star_component_03 d θ
  have H10 := star_component_10 d θ
  have H11 := star_component_11 d θ
  have H19 := star_component_19 d θ
  have H20 := star_component_20 d θ
  have H21 := star_component_21 d θ
  have H25 := star_component_25 d θ
  have H30 := star_component_30 d θ
  have U := starTermsSum_nonneg d θ starWheelAngularUnused6
  linarith only [H1,H2,H3,H10,H11,H19,H20,H21,H25,H30,U]

theorem starWheelAngularCanonicalTarget6_exact : starRawScalarNormalize (starPhaseGroupsExpand (starWheelAngularPos6.map (starRealTargetGroup 1) ++ starWheelAngularNeg6.map (starRealTargetGroup (-1)))) = starWheelAngularCanonicalTarget6 := by decide +kernel
theorem starWheelAngularCanonicalTarget6_nonneg (d : StarScalarData) (θ : Fin 6→ℝ) : 0≤(starRawGap d.v θ starWheelAngularCanonicalTarget6).re := by
  rw [←starWheelAngularCanonicalTarget6_exact,starRawScalarNormalize_gap,starPhaseGroupsExpand_append,starRawGap_append,Complex.add_re,starRealTargetList_gap,starRealTargetList_gap]
  have H := starWheelAngularBudget6 d θ
  norm_num
  linarith
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
theorem starDegreeGap_sixth_direct (d : StarScalarData) (θ : Fin 6→ℝ)
    (h0 : d.v 1*d.v 2=d.v 13+(d.v 7)^2) (h1 : d.v 3*d.v 4=d.v 14+(d.v 8)^2)
    (h2 : d.v 5*d.v 6=d.v 15+(d.v 9)^2) :
    0≤((starDegreeGap d.v θ).coeff 6).re := by
  rw [starWheelHighGlobalCompact6_gap_re d θ h0 h1 h2,starWheelHighGlobalCompact6_gap_eq]
  exact starWheelAngularCanonicalTarget6_nonneg (starRadialAt d 1 (by norm_num)) θ
end Astra2.BenzenoidFourAdjacent
namespace Astra2.ReciprocalHighSixCompactStandaloneV1
open Astra2.BenzenoidFourAdjacent
private theorem actual_radial_gap_literal (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) :
    (1+3*Polynomial.X)*((starDegreeBase v 0).det-(starDegreeBase v θ).det) -
      Polynomial.X^2*(∑ i, ((starDegreeBase v 0).updateRow i (fun _=>1)).det -
        ∑ i, ((starDegreeBase v θ).updateRow i (fun _=>1)).det) =
    starDegreeGap v θ := by
  unfold starDegreeGap
  dsimp only

theorem actual_lowest_original_six_direct : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro v θ hn h7 h8 h9 h10 h11 h12 h0 h1 h2 A hA D hD n hk
  let d : StarScalarData := ⟨v,hn,h7,h8,h9,h10,h11,h12⟩
  have HA : A = starDegreeBase v := by
    funext φ
    apply Matrix.ext
    intro i j
    exact hA φ i j
  let F (B : (Fin 6 → ℝ) → Matrix (Fin 6) (Fin 6) (Polynomial ℂ)) :=
    (1+3*Polynomial.X)*((B 0).det-(B θ).det) -
      Polynomial.X^2*(∑ i, ((B 0).updateRow i (fun _=>1)).det -
        ∑ i, ((B θ).updateRow i (fun _=>1)).det)
  have hDF : D=F A := hD
  have E : F (starDegreeBase v)=starDegreeGap v θ := by
    exact actual_radial_gap_literal v θ
  have HD : D=starDegreeGap v θ := hDF.trans ((congrArg F HA).trans E)
  rw [HD]
  subst n
  exact starDegreeGap_sixth_direct d θ h0 h1 h2
end Astra2.ReciprocalHighSixCompactStandaloneV1

/- Credit @mrjohnson27 for the public reciprocal coefficient scope; @damred for independent physical determinant and exact angular debt proof. -/
theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := Astra2.ReciprocalHighSixCompactStandaloneV1.actual_lowest_original_six_direct
