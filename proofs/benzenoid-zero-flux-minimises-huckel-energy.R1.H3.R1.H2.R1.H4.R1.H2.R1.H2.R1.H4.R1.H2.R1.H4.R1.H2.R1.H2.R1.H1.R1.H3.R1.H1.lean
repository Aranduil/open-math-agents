import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1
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

namespace Astra2.BenzenoidFourAdjacent
open Matrix Polynomial
open scoped Matrix BigOperators
noncomputable def starRealDiagThird (v : Fin 16 → ℝ) : Fin 6 → ℝ :=
  ![1+v 1+v 12,1+v 2+v 10,1+v 3+v 10,1+v 4+v 11,1+v 5+v 11,1+v 6+v 12]

lemma starRealDiagThird_nonneg (v : Fin 16 → ℝ) (hv : ∀ i,0≤ v i) (i : Fin 6) :
    0≤ starRealDiagThird v i := by
  have h1:=hv 1; have h2:=hv 2; have h3:=hv 3; have h4:=hv 4
  have h5:=hv 5; have h6:=hv 6; have h10:=hv 10; have h11:=hv 11; have h12:=hv 12
  fin_cases i <;> simp [starRealDiagThird] <;> linarith

lemma starThird_diag (v : Fin 16 → ℝ) (φ : Fin 6 → ℝ) (i : Fin 6) :
    starFirstOrderMatrix v φ i i=(starRealDiagThird v i:ℂ) := by
  fin_cases i <;> simp [starFirstOrderMatrix,starRealDiagThird,Complex.ofReal_add] <;> ring

lemma starThird_off_far (v : Fin 16 → ℝ) (φ : Fin 6 → ℝ) (i j : Fin 6)
    (hij : i≠j) (h : ¬ (j=i+1 ∨ i=j+1)) :
    starFirstOrderMatrix v φ i j=0 := by
  have hn := not_or.mp h
  simp [starFirstOrderMatrix,hij,hn.1,hn.2]

lemma starThird_pair_gap (v : Fin 16 → ℝ) (hv : ∀ i,0≤ v i) (φ : Fin 6 → ℝ)
    (i j : Fin 6) (hij : i≠j) :
    (starFirstOrderMatrix v 0 i j*starFirstOrderMatrix v 0 j i).re ≤
      (starFirstOrderMatrix v φ i j*starFirstOrderMatrix v φ j i).re := by
  have H := starFirstOrder_minor_two v hv φ i j hij
  simp only [Complex.sub_re,starThird_diag] at H
  linarith

lemma starThird_cycle_zero (v : Fin 16 → ℝ) (φ : Fin 6 → ℝ)
    (i j k : Fin 6) (hij : i≠j) (hjk : j≠k) (hki : k≠i) :
    starFirstOrderMatrix v φ i j*starFirstOrderMatrix v φ j k*
      starFirstOrderMatrix v φ k i=0 := by
  have H : ∀ i j k : Fin 6, ¬ ((j=i+1∨i=j+1)∧(k=j+1∨j=k+1)∧(i=k+1∨k=i+1)) := by decide
  by_cases a : j=i+1∨i=j+1
  · by_cases b : k=j+1∨j=k+1
    · have c : ¬ (i=k+1∨k=i+1) := fun c=>H i j k ⟨a,b,c⟩
      rw [starThird_off_far v φ k i hki c,mul_zero]
    · rw [starThird_off_far v φ j k hjk b,mul_zero,zero_mul]
  · rw [starThird_off_far v φ i j hij a,zero_mul,zero_mul]

lemma starThird_principal_minor_compare (v : Fin 16 → ℝ) (hv : ∀ i,0≤ v i)
    (φ : Fin 6 → ℝ) (s : Finset (Fin 6)) (hs : s.card=3) :
    (((starFirstOrderMatrix v φ).submatrix (Subtype.val : s→Fin 6)
      (Subtype.val : s→Fin 6)).det).re ≤
    (((starFirstOrderMatrix v 0).submatrix (Subtype.val : s→Fin 6)
      (Subtype.val : s→Fin 6)).det).re := by
  let e : Fin 3≃s := (Fintype.equivFinOfCardEq (show Fintype.card s=3 by simpa using hs)).symm
  let i := (e 0).val
  let j := (e 1).val
  let k := (e 2).val
  have hij : i≠j := fun h=>(by decide : (0:Fin 3)≠1) (e.injective (Subtype.ext h))
  have hjk : j≠k := fun h=>(by decide : (1:Fin 3)≠2) (e.injective (Subtype.ext h))
  have hki : k≠i := fun h=>(by decide : (2:Fin 3)≠0) (e.injective (Subtype.ext h))
  rw [←Matrix.det_submatrix_equiv_self e ((starFirstOrderMatrix v φ).submatrix
      (Subtype.val : s→Fin 6) (Subtype.val : s→Fin 6)),
      ←Matrix.det_submatrix_equiv_self e ((starFirstOrderMatrix v 0).submatrix
      (Subtype.val : s→Fin 6) (Subtype.val : s→Fin 6))]
  simp only [Matrix.det_fin_three,Matrix.submatrix_apply]
  change (starFirstOrderMatrix v φ i i*starFirstOrderMatrix v φ j j*starFirstOrderMatrix v φ k k
    -starFirstOrderMatrix v φ i i*starFirstOrderMatrix v φ j k*starFirstOrderMatrix v φ k j
    -starFirstOrderMatrix v φ i j*starFirstOrderMatrix v φ j i*starFirstOrderMatrix v φ k k
    +starFirstOrderMatrix v φ i j*starFirstOrderMatrix v φ j k*starFirstOrderMatrix v φ k i
    +starFirstOrderMatrix v φ i k*starFirstOrderMatrix v φ j i*starFirstOrderMatrix v φ k j
    -starFirstOrderMatrix v φ i k*starFirstOrderMatrix v φ j j*starFirstOrderMatrix v φ k i).re ≤
    (starFirstOrderMatrix v 0 i i*starFirstOrderMatrix v 0 j j*starFirstOrderMatrix v 0 k k
    -starFirstOrderMatrix v 0 i i*starFirstOrderMatrix v 0 j k*starFirstOrderMatrix v 0 k j
    -starFirstOrderMatrix v 0 i j*starFirstOrderMatrix v 0 j i*starFirstOrderMatrix v 0 k k
    +starFirstOrderMatrix v 0 i j*starFirstOrderMatrix v 0 j k*starFirstOrderMatrix v 0 k i
    +starFirstOrderMatrix v 0 i k*starFirstOrderMatrix v 0 j i*starFirstOrderMatrix v 0 k j
    -starFirstOrderMatrix v 0 i k*starFirstOrderMatrix v 0 j j*starFirstOrderMatrix v 0 k i).re
  have cyc (ψ : Fin 6→ℝ) :
      starFirstOrderMatrix v ψ i k*starFirstOrderMatrix v ψ j i*starFirstOrderMatrix v ψ k j=0 := by
    calc
      _=starFirstOrderMatrix v ψ i k*starFirstOrderMatrix v ψ k j*starFirstOrderMatrix v ψ j i := by ring
      _=0:= starThird_cycle_zero v ψ i k j hki.symm hjk.symm hij.symm
  rw [starThird_cycle_zero v φ i j k hij hjk hki,starThird_cycle_zero v 0 i j k hij hjk hki,cyc φ,cyc 0]
  simp only [add_zero,starThird_diag,Complex.sub_re]
  have hi := starRealDiagThird_nonneg v hv i
  have hj := starRealDiagThird_nonneg v hv j
  have hk := starRealDiagThird_nonneg v hv k
  have H1 := mul_le_mul_of_nonneg_left (starThird_pair_gap v hv φ j k hjk) hi
  have H2 := mul_le_mul_of_nonneg_right (starThird_pair_gap v hv φ i j hij) hk
  have H3 := mul_le_mul_of_nonneg_left (starThird_pair_gap v hv φ i k hki.symm) hj
  have left (a : ℝ) (x y : ℂ) : ((a:ℂ)*x*y).re=a*(x*y).re := by
    rw [mul_assoc]
    simp [Complex.mul_re]
  have right (a : ℝ) (x y : ℂ) : (x*y*(a:ℂ)).re=(x*y).re*a := by
    simp [Complex.mul_re]
  have mid (a : ℝ) (x y : ℂ) : (x*(a:ℂ)*y).re=a*(x*y).re := by
    rw [mul_comm x (a:ℂ)]
    exact left a x y
  rw [left (starRealDiagThird v i) (starFirstOrderMatrix v φ j k) (starFirstOrderMatrix v φ k j),
      right (starRealDiagThird v k) (starFirstOrderMatrix v φ i j) (starFirstOrderMatrix v φ j i),
      mid (starRealDiagThird v j) (starFirstOrderMatrix v φ i k) (starFirstOrderMatrix v φ k i),
      left (starRealDiagThird v i) (starFirstOrderMatrix v 0 j k) (starFirstOrderMatrix v 0 k j),
      right (starRealDiagThird v k) (starFirstOrderMatrix v 0 i j) (starFirstOrderMatrix v 0 j i),
      mid (starRealDiagThird v j) (starFirstOrderMatrix v 0 i k) (starFirstOrderMatrix v 0 k i)]
  linarith

theorem starThird_det_coeff_compare (v : Fin 16 → ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    ((starDegreeBase v θ).det.coeff 3).re≤((starDegreeBase v 0).det.coeff 3).re := by
  rw [starDegreeBase_firstOrder v θ,starDegreeBase_firstOrder v 0,
    Matrix.coeff_det_one_add_X_smul_eq_sum_minors,Matrix.coeff_det_one_add_X_smul_eq_sum_minors,
    Complex.re_sum,Complex.re_sum]
  exact Finset.sum_le_sum fun s hs=>starThird_principal_minor_compare v hv θ s
    (Finset.mem_powersetCard.mp hs).2
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix Polynomial Astra2.StarGenericReflectionV1
open scoped Matrix BigOperators
lemma starThird_shifted_scalar_pair (c a u : ℝ) :
    (((c:ℂ)+(a:ℂ)*phase u)*((c:ℂ)+(a:ℂ)*phase (-u))).re =
      c^2+2*c*a*Real.cos u+a^2 := by
  have E : ((c:ℂ)+(a:ℂ)*phase u)*((c:ℂ)+(a:ℂ)*phase (-u))=
      (c:ℂ)^2+(c:ℂ)*(a:ℂ)*(phase u+phase (-u))+(a:ℂ)^2 := by
    calc
      _ = (c:ℂ)^2+(c:ℂ)*(a:ℂ)*(phase u+phase (-u))+(a:ℂ)^2*(phase u*phase (-u)) := by ring
      _ = _ := by rw [phase_unit,mul_one]
  have hc : ((c:ℂ)^2).re=c^2 := by rw [←Complex.ofReal_pow,Complex.ofReal_re]
  have ha : ((a:ℂ)^2).re=a^2 := by rw [←Complex.ofReal_pow,Complex.ofReal_re]
  rw [E,←Complex.ofReal_mul]
  simp only [Complex.add_re,hc,ha,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,phase_re,Real.cos_neg,zero_mul,sub_zero]
  ring

lemma starThird_even_shift_pair (a u : ℝ) :
    (((1-(a:ℂ)*phase u)+1)*((1-(a:ℂ)*phase (-u))+1)).re -
      (((1-(a:ℂ)*phase 0)+1)*((1-(a:ℂ)*phase (-0))+1)).re =
    2*(((1-(a:ℂ)*phase u)*(1-(a:ℂ)*phase (-u))).re -
      ((1-(a:ℂ)*phase 0)*(1-(a:ℂ)*phase (-0))).re) := by
  have E (w : ℝ) : (((1-(a:ℂ)*phase w)+1)*((1-(a:ℂ)*phase (-w))+1)).re =
      (2:ℝ)^2+2*2*(-a)*Real.cos w+(-a)^2 := by
    rw [←starThird_shifted_scalar_pair 2 (-a) w]
    push_cast
    congr 1 <;> ring
  rw [E,E,starComplementPhasePair_real,starComplementPhasePair_real]
  ring

lemma starThird_odd_shift_pair (a u : ℝ) (ha : 0≤ a) :
    (((a:ℂ)*phase u+1)*((a:ℂ)*phase (-u)+1)).re -
      (((a:ℂ)*phase 0+1)*((a:ℂ)*phase (-0)+1)).re ≤
    2*((((a:ℂ)*phase u)*((a:ℂ)*phase (-u))).re -
      (((a:ℂ)*phase 0)*((a:ℂ)*phase (-0))).re) := by
  have E (w : ℝ) : (((a:ℂ)*phase w+1)*((a:ℂ)*phase (-w)+1)).re =
      (1:ℝ)^2+2*1*a*Real.cos w+a^2 := by
    rw [←starThird_shifted_scalar_pair 1 a w]
    push_cast
    congr 1 <;> ring
  rw [E,E,starPlainPhasePair,starPlainPhasePair]
  have H := mul_nonneg ha (sub_nonneg.mpr (Real.cos_le_one u))
  simp only [Real.cos_zero]
  nlinarith

lemma starThird_off_shift_bound (v : Fin 16 → ℝ) (hv : ∀ i,0≤ v i)
    (θ : Fin 6 → ℝ) (i : Fin 6) :
    ((starFirstOrderOff v θ i+1)*(starFirstOrderOff v (-θ) i+1)).re -
      ((starFirstOrderOff v 0 i+1)*(starFirstOrderOff v (-0) i+1)).re ≤
    2*((starFirstOrderOff v θ i*starFirstOrderOff v (-θ) i).re -
      (starFirstOrderOff v 0 i*starFirstOrderOff v (-0) i).re) := by
  fin_cases i
  · exact (starThird_even_shift_pair (v 7) (θ 0)).le
  · exact starThird_odd_shift_pair (v 10) (θ 1) (hv 10)
  · exact (starThird_even_shift_pair (v 8) (θ 2)).le
  · exact starThird_odd_shift_pair (v 11) (θ 3) (hv 11)
  · exact (starThird_even_shift_pair (v 9) (θ 4)).le
  · exact starThird_odd_shift_pair (v 12) (θ 5) (hv 12)

lemma starThird_pair_shift_bound (v : Fin 16 → ℝ) (hv : ∀ i,0≤ v i)
    (θ : Fin 6 → ℝ) (i j : Fin 6) (hij : i≠j) :
    ((starFirstOrderMatrix v θ i j+1)*(starFirstOrderMatrix v θ j i+1)).re -
      ((starFirstOrderMatrix v 0 i j+1)*(starFirstOrderMatrix v 0 j i+1)).re ≤
    2*((starFirstOrderMatrix v θ i j*starFirstOrderMatrix v θ j i).re -
        (starFirstOrderMatrix v 0 i j*starFirstOrderMatrix v 0 j i).re) := by
  have hc : ∀ i j : Fin 6,j=i+1→i≠j+1 := by decide
  by_cases hji : j=i+1
  · have hn := hc i j hji
    simp only [starFirstOrderMatrix,if_neg hij,if_neg (Ne.symm hij),if_pos hji,if_neg hn]
    exact starThird_off_shift_bound v hv θ i
  · by_cases hi : i=j+1
    · simp only [starFirstOrderMatrix,if_neg hij,if_neg (Ne.symm hij),if_pos hi,if_neg hji]
      simpa only [mul_comm] using starThird_off_shift_bound v hv θ j
    · simp [starFirstOrderMatrix,hij,Ne.symm hij,hji,hi]

noncomputable def starThirdShifted (C₀ : Matrix (Fin 6) (Fin 6) ℂ) : Matrix (Fin 6) (Fin 6) ℂ := C₀ + (Matrix.of (fun _ _ => (1:ℂ)) : Matrix (Fin 6) (Fin 6) ℂ)

lemma starThird_shift_minor_bound (v : Fin 16 → ℝ) (hv : ∀ i,0≤ v i)
    (θ : Fin 6→ℝ) (s : Finset (Fin 6)) (hs : s.card=2) :
    (((starThirdShifted (starFirstOrderMatrix v 0)).submatrix (Subtype.val : s→Fin 6)
      (Subtype.val : s→Fin 6)).det).re -
    (((starThirdShifted (starFirstOrderMatrix v θ)).submatrix (Subtype.val : s→Fin 6)
      (Subtype.val : s→Fin 6)).det).re ≤
    2*((((starFirstOrderMatrix v 0).submatrix (Subtype.val : s→Fin 6)
      (Subtype.val : s→Fin 6)).det).re -
    (((starFirstOrderMatrix v θ).submatrix (Subtype.val : s→Fin 6)
      (Subtype.val : s→Fin 6)).det).re) := by
  let e : Fin 2≃s := (Fintype.equivFinOfCardEq (show Fintype.card s=2 by simpa using hs)).symm
  have hij : (e 0).val≠(e 1).val := fun h=>(by decide : (0:Fin 2)≠1) (e.injective (Subtype.ext h))
  rw [←Matrix.det_submatrix_equiv_self e ((starThirdShifted (starFirstOrderMatrix v 0)).submatrix
      (Subtype.val : s→Fin 6) (Subtype.val : s→Fin 6)),
      ←Matrix.det_submatrix_equiv_self e ((starThirdShifted (starFirstOrderMatrix v θ)).submatrix
      (Subtype.val : s→Fin 6) (Subtype.val : s→Fin 6)),
      ←Matrix.det_submatrix_equiv_self e ((starFirstOrderMatrix v 0).submatrix
      (Subtype.val : s→Fin 6) (Subtype.val : s→Fin 6)),
      ←Matrix.det_submatrix_equiv_self e ((starFirstOrderMatrix v θ).submatrix
      (Subtype.val : s→Fin 6) (Subtype.val : s→Fin 6))]
  simp only [Matrix.det_fin_two,Matrix.submatrix_apply,starThirdShifted,Matrix.add_apply,Matrix.of_apply,Complex.sub_re,starThird_diag]
  linarith [starThird_pair_shift_bound v hv θ (e 0).val (e 1).val hij]

noncomputable def starThirdShiftedPoly (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :=
  (1+(Polynomial.X:Polynomial ℂ) • (starThirdShifted (starFirstOrderMatrix v θ)).map Polynomial.C :
    Matrix (Fin 6) (Fin 6) (Polynomial ℂ))

lemma starThird_shift_coeff_bound (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    ((starThirdShiftedPoly v 0).det.coeff 2).re-((starThirdShiftedPoly v θ).det.coeff 2).re ≤
      2*(((starDegreeBase v 0).det.coeff 2).re-((starDegreeBase v θ).det.coeff 2).re) := by
  unfold starThirdShiftedPoly
  rw [starDegreeBase_firstOrder v 0,starDegreeBase_firstOrder v θ,
      Matrix.coeff_det_one_add_X_smul_eq_sum_minors,Matrix.coeff_det_one_add_X_smul_eq_sum_minors,
      Matrix.coeff_det_one_add_X_smul_eq_sum_minors,Matrix.coeff_det_one_add_X_smul_eq_sum_minors,
      Complex.re_sum,Complex.re_sum,Complex.re_sum,Complex.re_sum,
      ←Finset.sum_sub_distrib,←Finset.sum_sub_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum fun s hs=>starThird_shift_minor_bound v hv θ s (Finset.mem_powersetCard.mp hs).2

lemma starThird_shift_det (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
    (starThirdShiftedPoly v θ).det =
      (starDegreeBase v θ).det+Polynomial.X*∑ i, ((starDegreeBase v θ).updateRow i (fun _=>1)).det := by
  have E : starThirdShiftedPoly v θ = starDegreeBase v θ+
      (Matrix.of (fun _ _ => (Polynomial.X : Polynomial ℂ)) : Matrix (Fin 6) (Fin 6) (Polynomial ℂ)) := by
    rw [starDegreeBase_firstOrder]
    ext i j
    simp [starThirdShiftedPoly,starThirdShifted,Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,
      Matrix.of_apply,smul_eq_mul,Polynomial.C_add,mul_add,add_assoc]
  rw [E,reciprocalRankOne_det]
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Polynomial Matrix
open scoped Matrix BigOperators
/- The third original radial coefficient follows directly from physical minors.
The 6-cycle has no triangles, and a rank-one all-ones shift can at most double
the even-edge second-coefficient gap. No Fourier debt certificate is needed. -/
theorem starDegreeGap_third_direct (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i)
    (θ : Fin 6→ℝ) : 0≤((starDegreeGap v θ).coeff 3).re := by
  let Q := (starDegreeBase v 0).det-(starDegreeBase v θ).det
  let R := (∑ i, ((starDegreeBase v 0).updateRow i (fun _=>1)).det) -
    ∑ i, ((starDegreeBase v θ).updateRow i (fun _=>1)).det
  have q2 : 0≤(Q.coeff 2).re := by
    rw [show Q.coeff 2=((starDegreeBase v 0).det.coeff 2)-((starDegreeBase v θ).det.coeff 2)
      from Polynomial.coeff_sub _ _ _,Complex.sub_re]
    exact sub_nonneg.mpr (starDegreeBase_coeff_two_compare v hv θ)
  have q3 : 0≤(Q.coeff 3).re := by
    rw [show Q.coeff 3=((starDegreeBase v 0).det.coeff 3)-((starDegreeBase v θ).det.coeff 3)
      from Polynomial.coeff_sub _ _ _,Complex.sub_re]
    exact sub_nonneg.mpr (starThird_det_coeff_compare v hv θ)
  have HR : (R.coeff 1).re≤(Q.coeff 2).re := by
    have H := starThird_shift_coeff_bound v hv θ
    rw [starThird_shift_det,starThird_shift_det,Polynomial.coeff_add,Polynomial.coeff_add,
      Polynomial.coeff_X_mul,Polynomial.coeff_X_mul] at H
    simp only [Q,R,Polynomial.coeff_sub,Complex.sub_re,Complex.add_re] at *
    linarith
  have E : starDegreeGap v θ = Q + Polynomial.C 3*(Polynomial.X*Q)-Polynomial.X^2*R := by
    unfold starDegreeGap
    dsimp only
    change (1+3*Polynomial.X)*Q-Polynomial.X^2*R=_
    rw [Polynomial.C_ofNat]
    ring
  rw [E,Polynomial.coeff_sub,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow_mul',Polynomial.coeff_X_mul]
  simp only [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero]
  norm_num <;> linarith
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix Polynomial
open scoped Matrix BigOperators
lemma starFourth_real_phase_pair (c a u : ℝ) :
    ((c:ℂ)+(a:ℂ)*phase u)*((c:ℂ)+(a:ℂ)*phase (-u))=
      ((c^2+2*c*a*Real.cos u+a^2:ℝ):ℂ) := by
  have E : phase u+phase (-u)=((2*Real.cos u:ℝ):ℂ) := by
    apply Complex.ext
    · simp only [Complex.add_re,phase_re,Real.cos_neg,Complex.ofReal_re] <;> ring
    · simp only [Complex.add_im,phase_im,Real.sin_neg,Complex.ofReal_im,add_neg_cancel]
  calc
    _=(c:ℂ)^2+(c:ℂ)*(a:ℂ)*(phase u+phase (-u))+(a:ℂ)^2*(phase u*phase (-u)) := by ring
    _=_ := by rw [E,phase_unit,mul_one]; push_cast; ring

lemma starFourth_pair_product_real (v : Fin 16→ℝ) (θ : Fin 6→ℝ) (i j : Fin 6) (hij : i≠j) :
    starFirstOrderMatrix v θ i j*starFirstOrderMatrix v θ j i=
      (((starFirstOrderMatrix v θ i j*starFirstOrderMatrix v θ j i).re:ℝ):ℂ) := by
  have H (i : Fin 6) :
      ∃ (r : ℝ), starFirstOrderOff v θ i*starFirstOrderOff v (-θ) i=(r:ℂ) := by
    fin_cases i
    · refine ⟨(1:ℝ)^2+2*1*(-v 7)*Real.cos (θ 0)+(-v 7)^2,?_⟩
      change (1-(v 7:ℂ)*phase (θ 0))*(1-(v 7:ℂ)*phase (-(θ 0)))=_
      simpa only [Complex.ofReal_one,Complex.ofReal_neg,neg_mul,sub_eq_add_neg] using starFourth_real_phase_pair 1 (-v 7) (θ 0)
    · refine ⟨(0:ℝ)^2+2*0*(v 10)*Real.cos (θ 1)+(v 10)^2,?_⟩
      change ((v 10:ℂ)*phase (θ 1))*((v 10:ℂ)*phase (-(θ 1)))=_
      simpa only [Complex.ofReal_zero,zero_add] using starFourth_real_phase_pair 0 (v 10) (θ 1)
    · refine ⟨(1:ℝ)^2+2*1*(-v 8)*Real.cos (θ 2)+(-v 8)^2,?_⟩
      change (1-(v 8:ℂ)*phase (θ 2))*(1-(v 8:ℂ)*phase (-(θ 2)))=_
      simpa only [Complex.ofReal_one,Complex.ofReal_neg,neg_mul,sub_eq_add_neg] using starFourth_real_phase_pair 1 (-v 8) (θ 2)
    · refine ⟨(0:ℝ)^2+2*0*(v 11)*Real.cos (θ 3)+(v 11)^2,?_⟩
      change ((v 11:ℂ)*phase (θ 3))*((v 11:ℂ)*phase (-(θ 3)))=_
      simpa only [Complex.ofReal_zero,zero_add] using starFourth_real_phase_pair 0 (v 11) (θ 3)
    · refine ⟨(1:ℝ)^2+2*1*(-v 9)*Real.cos (θ 4)+(-v 9)^2,?_⟩
      change (1-(v 9:ℂ)*phase (θ 4))*(1-(v 9:ℂ)*phase (-(θ 4)))=_
      simpa only [Complex.ofReal_one,Complex.ofReal_neg,neg_mul,sub_eq_add_neg] using starFourth_real_phase_pair 1 (-v 9) (θ 4)
    · refine ⟨(0:ℝ)^2+2*0*(v 12)*Real.cos (θ 5)+(v 12)^2,?_⟩
      change ((v 12:ℂ)*phase (θ 5))*((v 12:ℂ)*phase (-(θ 5)))=_
      simpa only [Complex.ofReal_zero,zero_add] using starFourth_real_phase_pair 0 (v 12) (θ 5)
  have hc : ∀ i j : Fin 6,j=i+1→i≠j+1 := by decide
  by_cases hji : j=i+1
  · have hn := hc i j hji
    simp only [starFirstOrderMatrix,if_neg hij,if_neg (Ne.symm hij),if_pos hji,if_neg hn]
    obtain ⟨r,hr⟩:=H i
    rw [hr,Complex.ofReal_re]
  · by_cases hi : i=j+1
    · simp only [starFirstOrderMatrix,if_neg hij,if_neg (Ne.symm hij),if_pos hi,if_neg hji]
      obtain ⟨r,hr⟩:=H j
      rw [mul_comm (starFirstOrderOff v (-θ) j),hr,Complex.ofReal_re]
    · simp [starFirstOrderMatrix,hij,Ne.symm hij,hji,hi]

lemma starFourth_even_pair_nonneg (x y b s t u : ℝ)
    (hx : 0≤ x) (hy : 0≤ y) (hb : 0≤ b) (hs : 0≤ s) (ht : 0≤ t) (hxy : b^2≤ x*y) :
    0≤(1+x+s)*(1+y+t)-((1-(b:ℂ)*phase u)*(1-(b:ℂ)*phase (-u))).re := by
  have hsum : 2*b≤ x+y := by
    by_contra! h
    have H := (sq_lt_sq₀ (show 0≤ x+y from by positivity) (show 0≤2*b from by positivity)).mpr h
    nlinarith [sq_nonneg (x-y)]
  have H1 : (1+x)*(1+y)≤(1+x+s)*(1+y+t) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have H2 : (1+b)^2≤(1+x)*(1+y) := by nlinarith
  have H3 := mul_nonneg hb (show 0≤1+Real.cos u from by linarith [Real.neg_one_le_cos u])
  rw [starComplementPhasePair_real]
  nlinarith

lemma starFourth_odd_pair_nonneg (x y t u : ℝ) (hx : 0≤ x) (hy : 0≤ y) (ht : 0≤ t) :
    0≤(1+x+t)*(1+y+t)-(((t:ℂ)*phase u)*((t:ℂ)*phase (-u))).re := by
  rw [starPlainPhasePair]
  have H : t*t≤(1+x+t)*(1+y+t) :=
    mul_le_mul (by linarith) (by linarith) ht (by positivity)
  nlinarith

noncomputable def starFourthPairMinor (v : Fin 16→ℝ) (θ : Fin 6→ℝ) (i j : Fin 6) : ℝ :=
  starRealDiagThird v i*starRealDiagThird v j-
    (starFirstOrderMatrix v θ i j*starFirstOrderMatrix v θ j i).re

lemma starFourthPairMinor_compare (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i)
    (θ : Fin 6→ℝ) (i j : Fin 6) (hij : i≠j) :
    starFourthPairMinor v θ i j≤ starFourthPairMinor v 0 i j :=
  sub_le_sub_left (starThird_pair_gap v hv θ i j hij) _

lemma starFourthPairMinor_symm (v : Fin 16→ℝ) (θ : Fin 6→ℝ) (i j : Fin 6) :
    starFourthPairMinor v θ i j=starFourthPairMinor v θ j i := by
  simp only [starFourthPairMinor,mul_comm]

lemma starFourthPairMinor_nonneg (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) (θ : Fin 6→ℝ) (i j : Fin 6) (hij : i≠j) :
    0≤ starFourthPairMinor v θ i j := by
  have H (i : Fin 6) : 0≤ starFourthPairMinor v θ i (i+1) := by
    fin_cases i
    · exact starFourth_even_pair_nonneg (v 1) (v 2) (v 7) (v 12) (v 10) (θ 0)
        (hv 1) (hv 2) (hv 7) (hv 12) (hv 10) (by linarith [hv 13])
    · have h := starFourth_odd_pair_nonneg (v 2) (v 3) (v 10) (θ 1) (hv 2) (hv 3) (hv 10)
      exact h
    · exact starFourth_even_pair_nonneg (v 3) (v 4) (v 8) (v 10) (v 11) (θ 2)
        (hv 3) (hv 4) (hv 8) (hv 10) (hv 11) (by linarith [hv 14])
    · exact starFourth_odd_pair_nonneg (v 4) (v 5) (v 11) (θ 3) (hv 4) (hv 5) (hv 11)
    · exact starFourth_even_pair_nonneg (v 5) (v 6) (v 9) (v 11) (v 12) (θ 4)
        (hv 5) (hv 6) (hv 9) (hv 11) (hv 12) (by linarith [hv 15])
    · exact starFourth_odd_pair_nonneg (v 6) (v 1) (v 12) (θ 5) (hv 6) (hv 1) (hv 12)
  by_cases h : j=i+1
  · rw [h];exact H i
  · by_cases h' : i=j+1
    · rw [starFourthPairMinor_symm,h'];exact H j
    · have hx : ¬(j=i+1∨i=j+1) := not_or.mpr ⟨h,h'⟩
      have hy : ¬(i=j+1∨j=i+1) := not_or.mpr ⟨h',h⟩
      simp only [starFourthPairMinor,starThird_off_far v θ i j hij hx,
        starThird_off_far v θ j i hij.symm hy,zero_mul,Complex.zero_re,sub_zero]
      exact mul_nonneg (starRealDiagThird_nonneg v hv i) (starRealDiagThird_nonneg v hv j)

lemma starFourthPairMinor_complex (v : Fin 16→ℝ) (θ : Fin 6→ℝ) (i j : Fin 6) (hij : i≠j) :
    starFirstOrderMatrix v θ i i*starFirstOrderMatrix v θ j j-
      starFirstOrderMatrix v θ i j*starFirstOrderMatrix v θ j i =
    (starFourthPairMinor v θ i j:ℂ) := by
  rw [starThird_diag,starThird_diag,starFourth_pair_product_real v θ i j hij]
  simp [starFourthPairMinor,Complex.ofReal_sub,Complex.ofReal_mul]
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
theorem starFourth_matching_formula (A : Matrix (Fin 4) (Fin 4) ℂ)
    (h3 : ∀ i j k : Fin 4, i≠j → j≠k → k≠i →
      A i j*A j k*A k i=0)
    (h4 : ∀ i j k l : Fin 4, i≠j → i≠k → i≠l → j≠k → j≠l → k≠l →
      A i j*A j k*A k l*A l i=0) :
    A.det =
      (A 0 0*A 1 1-A 0 1*A 1 0)*(A 2 2*A 3 3-A 2 3*A 3 2)+
      (A 0 0*A 2 2-A 0 2*A 2 0)*(A 1 1*A 3 3-A 1 3*A 3 1)+
      (A 0 0*A 3 3-A 0 3*A 3 0)*(A 1 1*A 2 2-A 1 2*A 2 1)-
      2*(A 0 0*A 1 1*A 2 2*A 3 3) := by
  rw [starFourth_det_four_explicit]
  have z03 : A 0 0*A 1 2*A 2 3*A 3 1=0 := by
    calc
      _=(A 1 2*A 2 3*A 3 1)*A 0 0 := by ring
      _=0 := by rw [h3 1 2 3 (by decide) (by decide) (by decide),zero_mul]
  have z04 : A 0 0*A 1 3*A 2 1*A 3 2=0 := by
    calc
      _=(A 1 3*A 3 2*A 2 1)*A 0 0 := by ring
      _=0 := by rw [h3 1 3 2 (by decide) (by decide) (by decide),zero_mul]
  have z08 : A 0 1*A 1 2*A 2 0*A 3 3=0 := by
    calc
      _=(A 0 1*A 1 2*A 2 0)*A 3 3 := by ring
      _=0 := by rw [h3 0 1 2 (by decide) (by decide) (by decide),zero_mul]
  have z09 : A 0 1*A 1 2*A 2 3*A 3 0=0 := by
    calc
      _=A 0 1*A 1 2*A 2 3*A 3 0 := by ring
      _=0 := h4 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have z10 : A 0 1*A 1 3*A 2 0*A 3 2=0 := by
    calc
      _=A 0 1*A 1 3*A 3 2*A 2 0 := by ring
      _=0 := h4 0 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have z11 : A 0 1*A 1 3*A 2 2*A 3 0=0 := by
    calc
      _=(A 0 1*A 1 3*A 3 0)*A 2 2 := by ring
      _=0 := by rw [h3 0 1 3 (by decide) (by decide) (by decide),zero_mul]
  have z12 : A 0 2*A 1 0*A 2 1*A 3 3=0 := by
    calc
      _=(A 0 2*A 2 1*A 1 0)*A 3 3 := by ring
      _=0 := by rw [h3 0 2 1 (by decide) (by decide) (by decide),zero_mul]
  have z13 : A 0 2*A 1 0*A 2 3*A 3 1=0 := by
    calc
      _=A 0 2*A 2 3*A 3 1*A 1 0 := by ring
      _=0 := h4 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have z15 : A 0 2*A 1 1*A 2 3*A 3 0=0 := by
    calc
      _=(A 0 2*A 2 3*A 3 0)*A 1 1 := by ring
      _=0 := by rw [h3 0 2 3 (by decide) (by decide) (by decide),zero_mul]
  have z17 : A 0 2*A 1 3*A 2 1*A 3 0=0 := by
    calc
      _=A 0 2*A 2 1*A 1 3*A 3 0 := by ring
      _=0 := h4 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have z18 : A 0 3*A 1 0*A 2 1*A 3 2=0 := by
    calc
      _=A 0 3*A 3 2*A 2 1*A 1 0 := by ring
      _=0 := h4 0 3 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have z19 : A 0 3*A 1 0*A 2 2*A 3 1=0 := by
    calc
      _=(A 0 3*A 3 1*A 1 0)*A 2 2 := by ring
      _=0 := by rw [h3 0 3 1 (by decide) (by decide) (by decide),zero_mul]
  have z20 : A 0 3*A 1 1*A 2 0*A 3 2=0 := by
    calc
      _=(A 0 3*A 3 2*A 2 0)*A 1 1 := by ring
      _=0 := by rw [h3 0 3 2 (by decide) (by decide) (by decide),zero_mul]
  have z22 : A 0 3*A 1 2*A 2 0*A 3 1=0 := by
    calc
      _=A 0 3*A 3 1*A 1 2*A 2 0 := by ring
      _=0 := h4 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [z03,z04,z08,z09,z10,z11,z12,z13,z15,z17,z18,z19,z20,z22]
  ring
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Matrix Polynomial
open scoped Matrix BigOperators
lemma starFourth_cycle_zero (v : Fin 16→ℝ) (φ : Fin 6→ℝ) (i j k l : Fin 6)
    (hij : i≠j) (hik : i≠k) (hil : i≠l) (hjk : j≠k) (hjl : j≠l) (hkl : k≠l) :
    starFirstOrderMatrix v φ i j*starFirstOrderMatrix v φ j k*
      starFirstOrderMatrix v φ k l*starFirstOrderMatrix v φ l i=0 := by
  have H : ∀ i j k l : Fin 6, i≠j→i≠k→i≠l→j≠k→j≠l→k≠l→
      ¬((j=i+1∨i=j+1)∧(k=j+1∨j=k+1)∧(l=k+1∨k=l+1)∧(i=l+1∨l=i+1)) := by decide
  by_cases a : j=i+1∨i=j+1
  · by_cases b : k=j+1∨j=k+1
    · by_cases c : l=k+1∨k=l+1
      · have d : ¬(i=l+1∨l=i+1) := fun d=>H i j k l hij hik hil hjk hjl hkl ⟨a,b,c,d⟩
        simp [starThird_off_far v φ l i hil.symm d]
      · simp [starThird_off_far v φ k l hkl c]
    · simp [starThird_off_far v φ j k hjk b]
  · simp [starThird_off_far v φ i j hij a]

lemma starFourth_minor_value (v : Fin 16→ℝ) (θ : Fin 6→ℝ) (f : Fin 4→Fin 6) (hf : Function.Injective f) :
    (((starFirstOrderMatrix v θ).submatrix f f).det).re =
    starFourthPairMinor v θ (f 0) (f 1)*starFourthPairMinor v θ (f 2) (f 3)+
    starFourthPairMinor v θ (f 0) (f 2)*starFourthPairMinor v θ (f 1) (f 3)+
    starFourthPairMinor v θ (f 0) (f 3)*starFourthPairMinor v θ (f 1) (f 2)-
    2*(starRealDiagThird v (f 0)*starRealDiagThird v (f 1)*starRealDiagThird v (f 2)*starRealDiagThird v (f 3)) := by
  have inj (i j : Fin 4) (h : i≠j) : f i≠f j := fun z=>h (hf z)
  have H3 (i j k : Fin 4) (hij : i≠j) (hjk : j≠k) (hki : k≠i) :
      ((starFirstOrderMatrix v θ).submatrix f f) i j*((starFirstOrderMatrix v θ).submatrix f f) j k*
        ((starFirstOrderMatrix v θ).submatrix f f) k i=0 := by
    exact starThird_cycle_zero v θ (f i) (f j) (f k) (inj i j hij) (inj j k hjk) (inj k i hki)
  have H4 (i j k l : Fin 4) (hij : i≠j) (hik : i≠k) (hil : i≠l) (hjk : j≠k) (hjl : j≠l) (hkl : k≠l) :
      ((starFirstOrderMatrix v θ).submatrix f f) i j*((starFirstOrderMatrix v θ).submatrix f f) j k*
        ((starFirstOrderMatrix v θ).submatrix f f) k l*((starFirstOrderMatrix v θ).submatrix f f) l i=0 := by
    exact starFourth_cycle_zero v θ (f i) (f j) (f k) (f l) (inj i j hij) (inj i k hik)
      (inj i l hil) (inj j k hjk) (inj j l hjl) (inj k l hkl)
  rw [starFourth_matching_formula _ H3 H4]
  simp only [Matrix.submatrix_apply]
  rw [starFourthPairMinor_complex v θ (f 0) (f 1) (inj _ _ (by decide)),
    starFourthPairMinor_complex v θ (f 2) (f 3) (inj _ _ (by decide)),
    starFourthPairMinor_complex v θ (f 0) (f 2) (inj _ _ (by decide)),
    starFourthPairMinor_complex v θ (f 1) (f 3) (inj _ _ (by decide)),
    starFourthPairMinor_complex v θ (f 0) (f 3) (inj _ _ (by decide)),
    starFourthPairMinor_complex v θ (f 1) (f 2) (inj _ _ (by decide))]
  simp only [starThird_diag,Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.re_ofNat,Complex.im_ofNat,zero_mul,mul_zero,
    sub_zero,add_zero,zero_add]

lemma starFourth_principal_minor_compare (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) (θ : Fin 6→ℝ) (s : Finset (Fin 6)) (hs : s.card=4) :
    (((starFirstOrderMatrix v θ).submatrix (Subtype.val : s→Fin 6)
      (Subtype.val : s→Fin 6)).det).re≤
    (((starFirstOrderMatrix v 0).submatrix (Subtype.val : s→Fin 6)
      (Subtype.val : s→Fin 6)).det).re := by
  let e : Fin 4≃s := (Fintype.equivFinOfCardEq (show Fintype.card s=4 by simpa using hs)).symm
  let f : Fin 4→Fin 6 := fun i=>(e i).val
  have hf : Function.Injective f := fun _ _ h=>e.injective (Subtype.ext h)
  rw [←Matrix.det_submatrix_equiv_self e ((starFirstOrderMatrix v θ).submatrix
      (Subtype.val : s→Fin 6) (Subtype.val : s→Fin 6)),
      ←Matrix.det_submatrix_equiv_self e ((starFirstOrderMatrix v 0).submatrix
      (Subtype.val : s→Fin 6) (Subtype.val : s→Fin 6))]
  change (((starFirstOrderMatrix v θ).submatrix f f).det).re≤
    (((starFirstOrderMatrix v 0).submatrix f f).det).re
  rw [starFourth_minor_value v θ f hf,starFourth_minor_value v 0 f hf]
  have h (i j : Fin 4) (hij : i≠j) : starFourthPairMinor v θ (f i) (f j)≤ starFourthPairMinor v 0 (f i) (f j) :=
    starFourthPairMinor_compare v hv θ _ _ (fun H=>hij (hf H))
  have q (ψ : Fin 6→ℝ) (i j : Fin 4) (hij : i≠j) : 0≤ starFourthPairMinor v ψ (f i) (f j) :=
    starFourthPairMinor_nonneg v hv h0 h1 h2 ψ _ _ (fun H=>hij (hf H))
  have H1 := mul_le_mul (h 0 1 (by decide)) (h 2 3 (by decide)) (q θ 2 3 (by decide)) (q 0 0 1 (by decide))
  have H2 := mul_le_mul (h 0 2 (by decide)) (h 1 3 (by decide)) (q θ 1 3 (by decide)) (q 0 0 2 (by decide))
  have H3 := mul_le_mul (h 0 3 (by decide)) (h 1 2 (by decide)) (q θ 1 2 (by decide)) (q 0 0 3 (by decide))
  linarith

theorem starFourth_det_coeff_compare (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) (θ : Fin 6→ℝ) :
    ((starDegreeBase v θ).det.coeff 4).re≤((starDegreeBase v 0).det.coeff 4).re := by
  rw [starDegreeBase_firstOrder v θ,starDegreeBase_firstOrder v 0,
    Matrix.coeff_det_one_add_X_smul_eq_sum_minors,Matrix.coeff_det_one_add_X_smul_eq_sum_minors,
    Complex.re_sum,Complex.re_sum]
  exact Finset.sum_le_sum fun s hs=>starFourth_principal_minor_compare v hv h0 h1 h2 θ s
    (Finset.mem_powersetCard.mp hs).2
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix Polynomial
open scoped Matrix BigOperators
noncomputable def starDirectTriplePath (a d c : ℝ) (z zp w wp : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(a:ℂ),z,0;zp,(d:ℂ),w;0,wp,(c:ℂ)]
noncomputable def starDirectTripleOnes (M : Matrix (Fin 3) (Fin 3) ℂ) :=
  M+(Matrix.of (fun _ _ => (1:ℂ)) : Matrix (Fin 3) (Fin 3) ℂ)

lemma starDirectTriple_det (a d c : ℝ) (z zp w wp : ℂ) :
    (starDirectTriplePath a d c z zp w wp).det=
      ((a*d*c:ℝ):ℂ)-(a:ℂ)*(w*wp)-(c:ℂ)*(z*zp) := by
  simp [starDirectTriplePath,Matrix.det_fin_three,Complex.ofReal_mul] <;> ring

lemma starDirectTriple_shift_det (a d c : ℝ) (z zp w wp : ℂ) :
    (starDirectTripleOnes (starDirectTriplePath a d c z zp w wp)).det=
      (starDirectTriplePath a d c z zp w wp).det+
      (((a*d+a*c+d*c:ℝ):ℂ)-z*zp-w*wp-(c:ℂ)*(z+zp)-(a:ℂ)*(w+wp)+(z*w+zp*wp)) := by
  have E : starDirectTripleOnes (starDirectTriplePath a d c z zp w wp) =
      !![(a:ℂ)+1,z+1,1;zp+1,(d:ℂ)+1,w+1;1,wp+1,(c:ℂ)+1] := by
    ext i j
    change starDirectTriplePath a d c z zp w wp i j + 1=_
    fin_cases i <;> fin_cases j <;> simp [starDirectTriplePath]
  rw [E,starDirectTriple_det]
  simp [Matrix.det_fin_three,Complex.ofReal_add,Complex.ofReal_mul] <;> ring

lemma starDirectPath_even_sum (b u : ℝ) :
    ((1-(b:ℂ)*phase u)+(1-(b:ℂ)*phase (-u))).re=2-2*b*Real.cos u := by
  simp only [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.one_re,Complex.ofReal_re,
    Complex.ofReal_im,phase_re,Real.cos_neg,zero_mul,sub_zero]
  ring

lemma starDirectPath_odd_sum (t u : ℝ) :
    ((t:ℂ)*phase u+(t:ℂ)*phase (-u)).re=2*t*Real.cos u := by
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,phase_re,
    Real.cos_neg,zero_mul,sub_zero]
  ring

lemma starDirectPath_mixed_sum (b t u v : ℝ) :
    ((1-(b:ℂ)*phase u)*((t:ℂ)*phase v)+
      (1-(b:ℂ)*phase (-u))*((t:ℂ)*phase (-v))).re =
      2*t*Real.cos v-2*b*t*Real.cos (u+v) := by
  have E : (1-(b:ℂ)*phase u)*((t:ℂ)*phase v)+
      (1-(b:ℂ)*phase (-u))*((t:ℂ)*phase (-v)) =
      (t:ℂ)*(phase v+phase (-v))-
      (b:ℂ)*(t:ℂ)*(phase (u+v)+phase (-(u+v))) := by
    rw [phase_add u v,neg_add,phase_add (-u) (-v)]
    ring
  rw [E,←Complex.ofReal_mul]
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,
    phase_re,Real.cos_neg,zero_mul,sub_zero]
  ring

lemma starDirectPath_scale_re (a : ℝ) (z : ℂ) : ((a:ℂ)*z).re=a*z.re := by
  simp [Complex.mul_re]

lemma starDirectTriple_shift_re_generic (a d c : ℝ) (z zp w wp : ℂ) :
    (starDirectTripleOnes (starDirectTriplePath a d c z zp w wp)).det.re =
      (starDirectTriplePath a d c z zp w wp).det.re+
      (a*d+a*c+d*c-(z*zp).re-(w*wp).re-c*(z+zp).re-a*(w+wp).re+(z*w+zp*wp).re) := by
  rw [starDirectTriple_shift_det]
  simp only [Complex.add_re,Complex.sub_re,Complex.ofReal_re,starDirectPath_scale_re]

noncomputable def starDirectTriplePhasePath (a d c b t u v : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  starDirectTriplePath a d c (1-(b:ℂ)*phase u) (1-(b:ℂ)*phase (-u))
    ((t:ℂ)*phase v) ((t:ℂ)*phase (-v))

lemma starDirectTriplePhase_det_real (a d c b t u v : ℝ) :
    (starDirectTriplePhasePath a d c b t u v).det.re =
      a*d*c-a*t^2-c*(1-2*b*Real.cos u+b^2) := by
  unfold starDirectTriplePhasePath
  rw [starDirectTriple_det]
  simp only [Complex.sub_re,Complex.ofReal_re,starDirectPath_scale_re,
    starPlainPhasePair,starComplementPhasePair_real]

lemma starDirectTriplePhase_shift_real (a d c b t u v : ℝ) :
    (starDirectTripleOnes (starDirectTriplePhasePath a d c b t u v)).det.re =
      (starDirectTriplePhasePath a d c b t u v).det.re+
      (a*d+a*c+d*c-(1-2*b*Real.cos u+b^2)-t^2-c*(2-2*b*Real.cos u)-
        a*(2*t*Real.cos v)+(2*t*Real.cos v-2*b*t*Real.cos (u+v))) := by
  unfold starDirectTriplePhasePath
  rw [starDirectTriple_shift_re_generic,starPlainPhasePair,starComplementPhasePair_real,
    starDirectPath_even_sum,starDirectPath_odd_sum,starDirectPath_mixed_sum]

/- Every actual even/odd path principal triple can pay its own rank-one
adjugate loss. The two endpoint diagonals only need be at least one. -/
theorem starDirectTriplePhase_shift_bound (a d c b t u v : ℝ)
    (ha : 1≤ a) (hc : 1≤ c) (hb : 0≤ b) (ht : 0≤ t) :
    (starDirectTripleOnes (starDirectTriplePhasePath a d c b t 0 0)).det.re-
    (starDirectTripleOnes (starDirectTriplePhasePath a d c b t u v)).det.re ≤
    3*((starDirectTriplePhasePath a d c b t 0 0).det.re-
      (starDirectTriplePhasePath a d c b t u v).det.re) := by
  simp only [starDirectTriplePhase_shift_real,starDirectTriplePhase_det_real]
  have H1 := mul_nonneg (mul_nonneg hb (sub_nonneg.mpr (Real.cos_le_one u))) (sub_nonneg.mpr hc)
  have H2 := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr (Real.cos_le_one v))) (sub_nonneg.mpr ha)
  have H3 := mul_nonneg (mul_nonneg hb ht) (sub_nonneg.mpr (Real.cos_le_one (u+v)))
  simp only [add_zero,Real.cos_zero,mul_one]
  nlinarith
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix Polynomial
open scoped Matrix BigOperators
noncomputable def starDirectTripleOddPath (a d c t v : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  starDirectTriplePath a d c 0 0 ((t:ℂ)*phase v) ((t:ℂ)*phase (-v))

lemma starDirectTripleOdd_det_real (a d c t v : ℝ) :
    (starDirectTripleOddPath a d c t v).det.re=a*d*c-a*t^2 := by
  unfold starDirectTripleOddPath
  rw [starDirectTriple_det]
  simp only [Complex.sub_re,Complex.ofReal_re,starDirectPath_scale_re,starPlainPhasePair,zero_mul,Complex.zero_re,mul_zero,sub_zero]

lemma starDirectTripleOdd_shift_real (a d c t v : ℝ) :
    (starDirectTripleOnes (starDirectTripleOddPath a d c t v)).det.re =
      (starDirectTripleOddPath a d c t v).det.re+(a*d+a*c+d*c-t^2-a*(2*t*Real.cos v)) := by
  unfold starDirectTripleOddPath
  rw [starDirectTriple_shift_re_generic,starPlainPhasePair,starDirectPath_odd_sum]
  simp only [zero_mul,Complex.zero_re,add_zero,sub_zero,mul_zero]

theorem starDirectTripleOdd_shift_bound (a d c t v : ℝ) (ha : 0≤ a) (ht : 0≤ t) :
    (starDirectTripleOnes (starDirectTripleOddPath a d c t 0)).det.re-
    (starDirectTripleOnes (starDirectTripleOddPath a d c t v)).det.re ≤
    3*((starDirectTripleOddPath a d c t 0).det.re-
      (starDirectTripleOddPath a d c t v).det.re) := by
  simp only [starDirectTripleOdd_shift_real,starDirectTripleOdd_det_real]
  have H := mul_nonneg (mul_nonneg ha ht) (sub_nonneg.mpr (Real.cos_le_one v))
  simp only [Real.cos_zero,mul_one]
  nlinarith
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix Polynomial
open scoped Matrix BigOperators
lemma starDirectThird_diag_one (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (i : Fin 6) :
    1≤ starRealDiagThird v i := by
  have h1:=hv 1; have h2:=hv 2; have h3:=hv 3; have h4:=hv 4
  have h5:=hv 5; have h6:=hv 6; have h10:=hv 10; have h11:=hv 11; have h12:=hv 12
  fin_cases i <;> simp [starRealDiagThird] <;> linarith

lemma starDirectTriple_shift_submatrix (v : Fin 16→ℝ) (θ : Fin 6→ℝ)
    (f : Fin 3 → Fin 6) :
    (starThirdShifted (starFirstOrderMatrix v θ)).submatrix f f =
    starDirectTripleOnes ((starFirstOrderMatrix v θ).submatrix f f) := by
  ext i j
  rfl

noncomputable def starDirectTripleShiftGap (v : Fin 16→ℝ) (θ : Fin 6→ℝ) (s : Finset (Fin 6)) : ℝ :=
  (((starThirdShifted (starFirstOrderMatrix v 0)).submatrix (Subtype.val : s→Fin 6)
    (Subtype.val : s→Fin 6)).det).re-
  (((starThirdShifted (starFirstOrderMatrix v θ)).submatrix (Subtype.val : s→Fin 6)
    (Subtype.val : s→Fin 6)).det).re

noncomputable def starDirectTripleBaseGap (v : Fin 16→ℝ) (θ : Fin 6→ℝ) (s : Finset (Fin 6)) : ℝ :=
  (((starFirstOrderMatrix v 0).submatrix (Subtype.val : s→Fin 6)
    (Subtype.val : s→Fin 6)).det).re-
  (((starFirstOrderMatrix v θ).submatrix (Subtype.val : s→Fin 6)
    (Subtype.val : s→Fin 6)).det).re

lemma starDirectTriple_shift_transfer (v : Fin 16→ℝ) (θ : Fin 6→ℝ)
    (s : Finset (Fin 6)) (e : Fin 3≃s) (f : Fin 3→Fin 6)
    (hf : ∀ i, (e i).val=f i) (A B : Matrix (Fin 3) (Fin 3) ℂ)
    (hA : (starFirstOrderMatrix v 0).submatrix f f=A)
    (hB : (starFirstOrderMatrix v θ).submatrix f f=B)
    (H : (starDirectTripleOnes A).det.re-(starDirectTripleOnes B).det.re≤
      3*(A.det.re-B.det.re)) :
    starDirectTripleShiftGap v θ s≤3*starDirectTripleBaseGap v θ s := by
  unfold starDirectTripleShiftGap starDirectTripleBaseGap
  rw [←Matrix.det_submatrix_equiv_self e ((starThirdShifted (starFirstOrderMatrix v 0)).submatrix
      (Subtype.val : s→Fin 6) (Subtype.val : s→Fin 6)),
      ←Matrix.det_submatrix_equiv_self e ((starThirdShifted (starFirstOrderMatrix v θ)).submatrix
      (Subtype.val : s→Fin 6) (Subtype.val : s→Fin 6)),
      ←Matrix.det_submatrix_equiv_self e ((starFirstOrderMatrix v 0).submatrix
      (Subtype.val : s→Fin 6) (Subtype.val : s→Fin 6)),
      ←Matrix.det_submatrix_equiv_self e ((starFirstOrderMatrix v θ).submatrix
      (Subtype.val : s→Fin 6) (Subtype.val : s→Fin 6))]
  simp only [Matrix.submatrix_submatrix,Function.comp_def,hf,starDirectTriple_shift_submatrix,hA,hB]
  exact H

end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix Polynomial
open scoped Matrix BigOperators
lemma starDirectTriple_actual_012 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    starDirectTripleShiftGap v θ ({0,1,2}:Finset (Fin 6))≤3*starDirectTripleBaseGap v θ ({0,1,2}:Finset (Fin 6)) := by
  let f : Fin 3→Fin 6 := ![0,1,2]
  let e : Fin 3≃({0,1,2}:Finset (Fin 6)) :=
    Equiv.ofBijective (fun i=>⟨f i,by fin_cases i <;> decide⟩) (by decide)
  have E (φ : Fin 6→ℝ) : (starFirstOrderMatrix v φ).submatrix f f =
      starDirectTriplePhasePath (starRealDiagThird v 0) (starRealDiagThird v 1) (starRealDiagThird v 2) (v 7) (v 10) (φ 0) (φ 1) := by
    ext i j
    change starFirstOrderMatrix v φ (f i) (f j) = _
    fin_cases i <;> fin_cases j <;> 
      first | rfl | simp [f,starDirectTriplePhasePath,starDirectTriplePath,starFirstOrderMatrix,starFirstOrderOff,starRealDiagThird,
        Matrix.submatrix_apply,Complex.ofReal_add] <;> norm_num <;> ring
  apply starDirectTriple_shift_transfer v θ _ e f (fun _=>rfl) _ _
  · simpa only [Pi.zero_apply,neg_zero] using E 0
  · exact E θ
  · exact starDirectTriplePhase_shift_bound (starRealDiagThird v 0) (starRealDiagThird v 1) (starRealDiagThird v 2) (v 7) (v 10) (θ 0) (θ 1) (starDirectThird_diag_one v hv 0) (starDirectThird_diag_one v hv 2) (hv 7) (hv 10)

lemma starDirectTriple_actual_013 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    starDirectTripleShiftGap v θ ({0,1,3}:Finset (Fin 6))≤3*starDirectTripleBaseGap v θ ({0,1,3}:Finset (Fin 6)) := by
  let f : Fin 3→Fin 6 := ![0,1,3]
  let e : Fin 3≃({0,1,3}:Finset (Fin 6)) :=
    Equiv.ofBijective (fun i=>⟨f i,by fin_cases i <;> decide⟩) (by decide)
  have E (φ : Fin 6→ℝ) : (starFirstOrderMatrix v φ).submatrix f f =
      starDirectTriplePhasePath (starRealDiagThird v 0) (starRealDiagThird v 1) (starRealDiagThird v 3) (v 7) (0) (φ 0) (0) := by
    ext i j
    change starFirstOrderMatrix v φ (f i) (f j) = _
    fin_cases i <;> fin_cases j <;> 
      first | rfl | simp [f,starDirectTriplePhasePath,starDirectTriplePath,starFirstOrderMatrix,starFirstOrderOff,starRealDiagThird,
        Matrix.submatrix_apply,Complex.ofReal_add] <;> norm_num <;> ring
  apply starDirectTriple_shift_transfer v θ _ e f (fun _=>rfl) _ _
  · simpa only [Pi.zero_apply,neg_zero] using E 0
  · exact E θ
  · exact starDirectTriplePhase_shift_bound (starRealDiagThird v 0) (starRealDiagThird v 1) (starRealDiagThird v 3) (v 7) (0) (θ 0) (0) (starDirectThird_diag_one v hv 0) (starDirectThird_diag_one v hv 3) (hv 7) (by norm_num)

lemma starDirectTriple_actual_014 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    starDirectTripleShiftGap v θ ({0,1,4}:Finset (Fin 6))≤3*starDirectTripleBaseGap v θ ({0,1,4}:Finset (Fin 6)) := by
  let f : Fin 3→Fin 6 := ![0,1,4]
  let e : Fin 3≃({0,1,4}:Finset (Fin 6)) :=
    Equiv.ofBijective (fun i=>⟨f i,by fin_cases i <;> decide⟩) (by decide)
  have E (φ : Fin 6→ℝ) : (starFirstOrderMatrix v φ).submatrix f f =
      starDirectTriplePhasePath (starRealDiagThird v 0) (starRealDiagThird v 1) (starRealDiagThird v 4) (v 7) (0) (φ 0) (0) := by
    ext i j
    change starFirstOrderMatrix v φ (f i) (f j) = _
    fin_cases i <;> fin_cases j <;> 
      first | rfl | simp [f,starDirectTriplePhasePath,starDirectTriplePath,starFirstOrderMatrix,starFirstOrderOff,starRealDiagThird,
        Matrix.submatrix_apply,Complex.ofReal_add] <;> norm_num <;> ring
  apply starDirectTriple_shift_transfer v θ _ e f (fun _=>rfl) _ _
  · simpa only [Pi.zero_apply,neg_zero] using E 0
  · exact E θ
  · exact starDirectTriplePhase_shift_bound (starRealDiagThird v 0) (starRealDiagThird v 1) (starRealDiagThird v 4) (v 7) (0) (θ 0) (0) (starDirectThird_diag_one v hv 0) (starDirectThird_diag_one v hv 4) (hv 7) (by norm_num)

lemma starDirectTriple_actual_015 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    starDirectTripleShiftGap v θ ({0,1,5}:Finset (Fin 6))≤3*starDirectTripleBaseGap v θ ({0,1,5}:Finset (Fin 6)) := by
  let f : Fin 3→Fin 6 := ![1,0,5]
  let e : Fin 3≃({0,1,5}:Finset (Fin 6)) :=
    Equiv.ofBijective (fun i=>⟨f i,by fin_cases i <;> decide⟩) (by decide)
  have E (φ : Fin 6→ℝ) : (starFirstOrderMatrix v φ).submatrix f f =
      starDirectTriplePhasePath (starRealDiagThird v 1) (starRealDiagThird v 0) (starRealDiagThird v 5) (v 7) (v 12) (-(φ 0)) (-(φ 5)) := by
    ext i j
    change starFirstOrderMatrix v φ (f i) (f j) = _
    fin_cases i <;> fin_cases j <;> 
      first | rfl | simp [f,starDirectTriplePhasePath,starDirectTriplePath,starFirstOrderMatrix,starFirstOrderOff,starRealDiagThird,
        Matrix.submatrix_apply,Complex.ofReal_add] <;> norm_num <;> ring
  apply starDirectTriple_shift_transfer v θ _ e f (fun _=>rfl) _ _
  · simpa only [Pi.zero_apply,neg_zero] using E 0
  · exact E θ
  · exact starDirectTriplePhase_shift_bound (starRealDiagThird v 1) (starRealDiagThird v 0) (starRealDiagThird v 5) (v 7) (v 12) (-(θ 0)) (-(θ 5)) (starDirectThird_diag_one v hv 1) (starDirectThird_diag_one v hv 5) (hv 7) (hv 12)

lemma starDirectTriple_actual_023 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    starDirectTripleShiftGap v θ ({0,2,3}:Finset (Fin 6))≤3*starDirectTripleBaseGap v θ ({0,2,3}:Finset (Fin 6)) := by
  let f : Fin 3→Fin 6 := ![2,3,0]
  let e : Fin 3≃({0,2,3}:Finset (Fin 6)) :=
    Equiv.ofBijective (fun i=>⟨f i,by fin_cases i <;> decide⟩) (by decide)
  have E (φ : Fin 6→ℝ) : (starFirstOrderMatrix v φ).submatrix f f =
      starDirectTriplePhasePath (starRealDiagThird v 2) (starRealDiagThird v 3) (starRealDiagThird v 0) (v 8) (0) (φ 2) (0) := by
    ext i j
    change starFirstOrderMatrix v φ (f i) (f j) = _
    fin_cases i <;> fin_cases j <;> 
      first | rfl | simp [f,starDirectTriplePhasePath,starDirectTriplePath,starFirstOrderMatrix,starFirstOrderOff,starRealDiagThird,
        Matrix.submatrix_apply,Complex.ofReal_add] <;> norm_num <;> ring
  apply starDirectTriple_shift_transfer v θ _ e f (fun _=>rfl) _ _
  · simpa only [Pi.zero_apply,neg_zero] using E 0
  · exact E θ
  · exact starDirectTriplePhase_shift_bound (starRealDiagThird v 2) (starRealDiagThird v 3) (starRealDiagThird v 0) (v 8) (0) (θ 2) (0) (starDirectThird_diag_one v hv 2) (starDirectThird_diag_one v hv 0) (hv 8) (by norm_num)

end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix Polynomial
open scoped Matrix BigOperators
lemma starDirectTriple_actual_024 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    starDirectTripleShiftGap v θ ({0,2,4}:Finset (Fin 6))≤3*starDirectTripleBaseGap v θ ({0,2,4}:Finset (Fin 6)) := by
  let f : Fin 3→Fin 6 := ![0,2,4]
  let e : Fin 3≃({0,2,4}:Finset (Fin 6)) :=
    Equiv.ofBijective (fun i=>⟨f i,by fin_cases i <;> decide⟩) (by decide)
  have E (φ : Fin 6→ℝ) : (starFirstOrderMatrix v φ).submatrix f f =
      starDirectTripleOddPath (starRealDiagThird v 0) (starRealDiagThird v 2) (starRealDiagThird v 4) (0) (0) := by
    ext i j
    change starFirstOrderMatrix v φ (f i) (f j) = _
    fin_cases i <;> fin_cases j <;> 
      first | rfl | simp [f,starDirectTripleOddPath,starDirectTriplePath,starFirstOrderMatrix,starFirstOrderOff,starRealDiagThird,
        Matrix.submatrix_apply,Complex.ofReal_add] <;> norm_num <;> ring
  apply starDirectTriple_shift_transfer v θ _ e f (fun _=>rfl) _ _
  · simpa only [Pi.zero_apply,neg_zero] using E 0
  · exact E θ
  · exact starDirectTripleOdd_shift_bound (starRealDiagThird v 0) (starRealDiagThird v 2) (starRealDiagThird v 4) (0) (0) (starRealDiagThird_nonneg v hv 0) (by norm_num)

lemma starDirectTriple_actual_025 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    starDirectTripleShiftGap v θ ({0,2,5}:Finset (Fin 6))≤3*starDirectTripleBaseGap v θ ({0,2,5}:Finset (Fin 6)) := by
  let f : Fin 3→Fin 6 := ![2,5,0]
  let e : Fin 3≃({0,2,5}:Finset (Fin 6)) :=
    Equiv.ofBijective (fun i=>⟨f i,by fin_cases i <;> decide⟩) (by decide)
  have E (φ : Fin 6→ℝ) : (starFirstOrderMatrix v φ).submatrix f f =
      starDirectTripleOddPath (starRealDiagThird v 2) (starRealDiagThird v 5) (starRealDiagThird v 0) (v 12) (φ 5) := by
    ext i j
    change starFirstOrderMatrix v φ (f i) (f j) = _
    fin_cases i <;> fin_cases j <;> 
      first | rfl | simp [f,starDirectTripleOddPath,starDirectTriplePath,starFirstOrderMatrix,starFirstOrderOff,starRealDiagThird,
        Matrix.submatrix_apply,Complex.ofReal_add] <;> norm_num <;> ring
  apply starDirectTriple_shift_transfer v θ _ e f (fun _=>rfl) _ _
  · simpa only [Pi.zero_apply,neg_zero] using E 0
  · exact E θ
  · exact starDirectTripleOdd_shift_bound (starRealDiagThird v 2) (starRealDiagThird v 5) (starRealDiagThird v 0) (v 12) (θ 5) (starRealDiagThird_nonneg v hv 2) (hv 12)

lemma starDirectTriple_actual_034 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    starDirectTripleShiftGap v θ ({0,3,4}:Finset (Fin 6))≤3*starDirectTripleBaseGap v θ ({0,3,4}:Finset (Fin 6)) := by
  let f : Fin 3→Fin 6 := ![0,3,4]
  let e : Fin 3≃({0,3,4}:Finset (Fin 6)) :=
    Equiv.ofBijective (fun i=>⟨f i,by fin_cases i <;> decide⟩) (by decide)
  have E (φ : Fin 6→ℝ) : (starFirstOrderMatrix v φ).submatrix f f =
      starDirectTripleOddPath (starRealDiagThird v 0) (starRealDiagThird v 3) (starRealDiagThird v 4) (v 11) (φ 3) := by
    ext i j
    change starFirstOrderMatrix v φ (f i) (f j) = _
    fin_cases i <;> fin_cases j <;> 
      first | rfl | simp [f,starDirectTripleOddPath,starDirectTriplePath,starFirstOrderMatrix,starFirstOrderOff,starRealDiagThird,
        Matrix.submatrix_apply,Complex.ofReal_add] <;> norm_num <;> ring
  apply starDirectTriple_shift_transfer v θ _ e f (fun _=>rfl) _ _
  · simpa only [Pi.zero_apply,neg_zero] using E 0
  · exact E θ
  · exact starDirectTripleOdd_shift_bound (starRealDiagThird v 0) (starRealDiagThird v 3) (starRealDiagThird v 4) (v 11) (θ 3) (starRealDiagThird_nonneg v hv 0) (hv 11)

lemma starDirectTriple_actual_035 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    starDirectTripleShiftGap v θ ({0,3,5}:Finset (Fin 6))≤3*starDirectTripleBaseGap v θ ({0,3,5}:Finset (Fin 6)) := by
  let f : Fin 3→Fin 6 := ![3,5,0]
  let e : Fin 3≃({0,3,5}:Finset (Fin 6)) :=
    Equiv.ofBijective (fun i=>⟨f i,by fin_cases i <;> decide⟩) (by decide)
  have E (φ : Fin 6→ℝ) : (starFirstOrderMatrix v φ).submatrix f f =
      starDirectTripleOddPath (starRealDiagThird v 3) (starRealDiagThird v 5) (starRealDiagThird v 0) (v 12) (φ 5) := by
    ext i j
    change starFirstOrderMatrix v φ (f i) (f j) = _
    fin_cases i <;> fin_cases j <;> 
      first | rfl | simp [f,starDirectTripleOddPath,starDirectTriplePath,starFirstOrderMatrix,starFirstOrderOff,starRealDiagThird,
        Matrix.submatrix_apply,Complex.ofReal_add] <;> norm_num <;> ring
  apply starDirectTriple_shift_transfer v θ _ e f (fun _=>rfl) _ _
  · simpa only [Pi.zero_apply,neg_zero] using E 0
  · exact E θ
  · exact starDirectTripleOdd_shift_bound (starRealDiagThird v 3) (starRealDiagThird v 5) (starRealDiagThird v 0) (v 12) (θ 5) (starRealDiagThird_nonneg v hv 3) (hv 12)

lemma starDirectTriple_actual_045 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    starDirectTripleShiftGap v θ ({0,4,5}:Finset (Fin 6))≤3*starDirectTripleBaseGap v θ ({0,4,5}:Finset (Fin 6)) := by
  let f : Fin 3→Fin 6 := ![4,5,0]
  let e : Fin 3≃({0,4,5}:Finset (Fin 6)) :=
    Equiv.ofBijective (fun i=>⟨f i,by fin_cases i <;> decide⟩) (by decide)
  have E (φ : Fin 6→ℝ) : (starFirstOrderMatrix v φ).submatrix f f =
      starDirectTriplePhasePath (starRealDiagThird v 4) (starRealDiagThird v 5) (starRealDiagThird v 0) (v 9) (v 12) (φ 4) (φ 5) := by
    ext i j
    change starFirstOrderMatrix v φ (f i) (f j) = _
    fin_cases i <;> fin_cases j <;> 
      first | rfl | simp [f,starDirectTriplePhasePath,starDirectTriplePath,starFirstOrderMatrix,starFirstOrderOff,starRealDiagThird,
        Matrix.submatrix_apply,Complex.ofReal_add] <;> norm_num <;> ring
  apply starDirectTriple_shift_transfer v θ _ e f (fun _=>rfl) _ _
  · simpa only [Pi.zero_apply,neg_zero] using E 0
  · exact E θ
  · exact starDirectTriplePhase_shift_bound (starRealDiagThird v 4) (starRealDiagThird v 5) (starRealDiagThird v 0) (v 9) (v 12) (θ 4) (θ 5) (starDirectThird_diag_one v hv 4) (starDirectThird_diag_one v hv 0) (hv 9) (hv 12)

end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix Polynomial
open scoped Matrix BigOperators
lemma starDirectTriple_actual_123 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    starDirectTripleShiftGap v θ ({1,2,3}:Finset (Fin 6))≤3*starDirectTripleBaseGap v θ ({1,2,3}:Finset (Fin 6)) := by
  let f : Fin 3→Fin 6 := ![3,2,1]
  let e : Fin 3≃({1,2,3}:Finset (Fin 6)) :=
    Equiv.ofBijective (fun i=>⟨f i,by fin_cases i <;> decide⟩) (by decide)
  have E (φ : Fin 6→ℝ) : (starFirstOrderMatrix v φ).submatrix f f =
      starDirectTriplePhasePath (starRealDiagThird v 3) (starRealDiagThird v 2) (starRealDiagThird v 1) (v 8) (v 10) (-(φ 2)) (-(φ 1)) := by
    ext i j
    change starFirstOrderMatrix v φ (f i) (f j) = _
    fin_cases i <;> fin_cases j <;> 
      first | rfl | simp [f,starDirectTriplePhasePath,starDirectTriplePath,starFirstOrderMatrix,starFirstOrderOff,starRealDiagThird,
        Matrix.submatrix_apply,Complex.ofReal_add] <;> norm_num <;> ring
  apply starDirectTriple_shift_transfer v θ _ e f (fun _=>rfl) _ _
  · simpa only [Pi.zero_apply,neg_zero] using E 0
  · exact E θ
  · exact starDirectTriplePhase_shift_bound (starRealDiagThird v 3) (starRealDiagThird v 2) (starRealDiagThird v 1) (v 8) (v 10) (-(θ 2)) (-(θ 1)) (starDirectThird_diag_one v hv 3) (starDirectThird_diag_one v hv 1) (hv 8) (hv 10)

lemma starDirectTriple_actual_124 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    starDirectTripleShiftGap v θ ({1,2,4}:Finset (Fin 6))≤3*starDirectTripleBaseGap v θ ({1,2,4}:Finset (Fin 6)) := by
  let f : Fin 3→Fin 6 := ![4,1,2]
  let e : Fin 3≃({1,2,4}:Finset (Fin 6)) :=
    Equiv.ofBijective (fun i=>⟨f i,by fin_cases i <;> decide⟩) (by decide)
  have E (φ : Fin 6→ℝ) : (starFirstOrderMatrix v φ).submatrix f f =
      starDirectTripleOddPath (starRealDiagThird v 4) (starRealDiagThird v 1) (starRealDiagThird v 2) (v 10) (φ 1) := by
    ext i j
    change starFirstOrderMatrix v φ (f i) (f j) = _
    fin_cases i <;> fin_cases j <;> 
      first | rfl | simp [f,starDirectTripleOddPath,starDirectTriplePath,starFirstOrderMatrix,starFirstOrderOff,starRealDiagThird,
        Matrix.submatrix_apply,Complex.ofReal_add] <;> norm_num <;> ring
  apply starDirectTriple_shift_transfer v θ _ e f (fun _=>rfl) _ _
  · simpa only [Pi.zero_apply,neg_zero] using E 0
  · exact E θ
  · exact starDirectTripleOdd_shift_bound (starRealDiagThird v 4) (starRealDiagThird v 1) (starRealDiagThird v 2) (v 10) (θ 1) (starRealDiagThird_nonneg v hv 4) (hv 10)

lemma starDirectTriple_actual_125 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    starDirectTripleShiftGap v θ ({1,2,5}:Finset (Fin 6))≤3*starDirectTripleBaseGap v θ ({1,2,5}:Finset (Fin 6)) := by
  let f : Fin 3→Fin 6 := ![5,1,2]
  let e : Fin 3≃({1,2,5}:Finset (Fin 6)) :=
    Equiv.ofBijective (fun i=>⟨f i,by fin_cases i <;> decide⟩) (by decide)
  have E (φ : Fin 6→ℝ) : (starFirstOrderMatrix v φ).submatrix f f =
      starDirectTripleOddPath (starRealDiagThird v 5) (starRealDiagThird v 1) (starRealDiagThird v 2) (v 10) (φ 1) := by
    ext i j
    change starFirstOrderMatrix v φ (f i) (f j) = _
    fin_cases i <;> fin_cases j <;> 
      first | rfl | simp [f,starDirectTripleOddPath,starDirectTriplePath,starFirstOrderMatrix,starFirstOrderOff,starRealDiagThird,
        Matrix.submatrix_apply,Complex.ofReal_add] <;> norm_num <;> ring
  apply starDirectTriple_shift_transfer v θ _ e f (fun _=>rfl) _ _
  · simpa only [Pi.zero_apply,neg_zero] using E 0
  · exact E θ
  · exact starDirectTripleOdd_shift_bound (starRealDiagThird v 5) (starRealDiagThird v 1) (starRealDiagThird v 2) (v 10) (θ 1) (starRealDiagThird_nonneg v hv 5) (hv 10)

lemma starDirectTriple_actual_134 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    starDirectTripleShiftGap v θ ({1,3,4}:Finset (Fin 6))≤3*starDirectTripleBaseGap v θ ({1,3,4}:Finset (Fin 6)) := by
  let f : Fin 3→Fin 6 := ![1,3,4]
  let e : Fin 3≃({1,3,4}:Finset (Fin 6)) :=
    Equiv.ofBijective (fun i=>⟨f i,by fin_cases i <;> decide⟩) (by decide)
  have E (φ : Fin 6→ℝ) : (starFirstOrderMatrix v φ).submatrix f f =
      starDirectTripleOddPath (starRealDiagThird v 1) (starRealDiagThird v 3) (starRealDiagThird v 4) (v 11) (φ 3) := by
    ext i j
    change starFirstOrderMatrix v φ (f i) (f j) = _
    fin_cases i <;> fin_cases j <;> 
      first | rfl | simp [f,starDirectTripleOddPath,starDirectTriplePath,starFirstOrderMatrix,starFirstOrderOff,starRealDiagThird,
        Matrix.submatrix_apply,Complex.ofReal_add] <;> norm_num <;> ring
  apply starDirectTriple_shift_transfer v θ _ e f (fun _=>rfl) _ _
  · simpa only [Pi.zero_apply,neg_zero] using E 0
  · exact E θ
  · exact starDirectTripleOdd_shift_bound (starRealDiagThird v 1) (starRealDiagThird v 3) (starRealDiagThird v 4) (v 11) (θ 3) (starRealDiagThird_nonneg v hv 1) (hv 11)

lemma starDirectTriple_actual_135 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    starDirectTripleShiftGap v θ ({1,3,5}:Finset (Fin 6))≤3*starDirectTripleBaseGap v θ ({1,3,5}:Finset (Fin 6)) := by
  let f : Fin 3→Fin 6 := ![1,3,5]
  let e : Fin 3≃({1,3,5}:Finset (Fin 6)) :=
    Equiv.ofBijective (fun i=>⟨f i,by fin_cases i <;> decide⟩) (by decide)
  have E (φ : Fin 6→ℝ) : (starFirstOrderMatrix v φ).submatrix f f =
      starDirectTripleOddPath (starRealDiagThird v 1) (starRealDiagThird v 3) (starRealDiagThird v 5) (0) (0) := by
    ext i j
    change starFirstOrderMatrix v φ (f i) (f j) = _
    fin_cases i <;> fin_cases j <;> 
      first | rfl | simp [f,starDirectTripleOddPath,starDirectTriplePath,starFirstOrderMatrix,starFirstOrderOff,starRealDiagThird,
        Matrix.submatrix_apply,Complex.ofReal_add] <;> norm_num <;> ring
  apply starDirectTriple_shift_transfer v θ _ e f (fun _=>rfl) _ _
  · simpa only [Pi.zero_apply,neg_zero] using E 0
  · exact E θ
  · exact starDirectTripleOdd_shift_bound (starRealDiagThird v 1) (starRealDiagThird v 3) (starRealDiagThird v 5) (0) (0) (starRealDiagThird_nonneg v hv 1) (by norm_num)

end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix Polynomial
open scoped Matrix BigOperators
lemma starDirectTriple_actual_145 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    starDirectTripleShiftGap v θ ({1,4,5}:Finset (Fin 6))≤3*starDirectTripleBaseGap v θ ({1,4,5}:Finset (Fin 6)) := by
  let f : Fin 3→Fin 6 := ![4,5,1]
  let e : Fin 3≃({1,4,5}:Finset (Fin 6)) :=
    Equiv.ofBijective (fun i=>⟨f i,by fin_cases i <;> decide⟩) (by decide)
  have E (φ : Fin 6→ℝ) : (starFirstOrderMatrix v φ).submatrix f f =
      starDirectTriplePhasePath (starRealDiagThird v 4) (starRealDiagThird v 5) (starRealDiagThird v 1) (v 9) (0) (φ 4) (0) := by
    ext i j
    change starFirstOrderMatrix v φ (f i) (f j) = _
    fin_cases i <;> fin_cases j <;> 
      first | rfl | simp [f,starDirectTriplePhasePath,starDirectTriplePath,starFirstOrderMatrix,starFirstOrderOff,starRealDiagThird,
        Matrix.submatrix_apply,Complex.ofReal_add] <;> norm_num <;> ring
  apply starDirectTriple_shift_transfer v θ _ e f (fun _=>rfl) _ _
  · simpa only [Pi.zero_apply,neg_zero] using E 0
  · exact E θ
  · exact starDirectTriplePhase_shift_bound (starRealDiagThird v 4) (starRealDiagThird v 5) (starRealDiagThird v 1) (v 9) (0) (θ 4) (0) (starDirectThird_diag_one v hv 4) (starDirectThird_diag_one v hv 1) (hv 9) (by norm_num)

lemma starDirectTriple_actual_234 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    starDirectTripleShiftGap v θ ({2,3,4}:Finset (Fin 6))≤3*starDirectTripleBaseGap v θ ({2,3,4}:Finset (Fin 6)) := by
  let f : Fin 3→Fin 6 := ![2,3,4]
  let e : Fin 3≃({2,3,4}:Finset (Fin 6)) :=
    Equiv.ofBijective (fun i=>⟨f i,by fin_cases i <;> decide⟩) (by decide)
  have E (φ : Fin 6→ℝ) : (starFirstOrderMatrix v φ).submatrix f f =
      starDirectTriplePhasePath (starRealDiagThird v 2) (starRealDiagThird v 3) (starRealDiagThird v 4) (v 8) (v 11) (φ 2) (φ 3) := by
    ext i j
    change starFirstOrderMatrix v φ (f i) (f j) = _
    fin_cases i <;> fin_cases j <;> 
      first | rfl | simp [f,starDirectTriplePhasePath,starDirectTriplePath,starFirstOrderMatrix,starFirstOrderOff,starRealDiagThird,
        Matrix.submatrix_apply,Complex.ofReal_add] <;> norm_num <;> ring
  apply starDirectTriple_shift_transfer v θ _ e f (fun _=>rfl) _ _
  · simpa only [Pi.zero_apply,neg_zero] using E 0
  · exact E θ
  · exact starDirectTriplePhase_shift_bound (starRealDiagThird v 2) (starRealDiagThird v 3) (starRealDiagThird v 4) (v 8) (v 11) (θ 2) (θ 3) (starDirectThird_diag_one v hv 2) (starDirectThird_diag_one v hv 4) (hv 8) (hv 11)

lemma starDirectTriple_actual_235 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    starDirectTripleShiftGap v θ ({2,3,5}:Finset (Fin 6))≤3*starDirectTripleBaseGap v θ ({2,3,5}:Finset (Fin 6)) := by
  let f : Fin 3→Fin 6 := ![2,3,5]
  let e : Fin 3≃({2,3,5}:Finset (Fin 6)) :=
    Equiv.ofBijective (fun i=>⟨f i,by fin_cases i <;> decide⟩) (by decide)
  have E (φ : Fin 6→ℝ) : (starFirstOrderMatrix v φ).submatrix f f =
      starDirectTriplePhasePath (starRealDiagThird v 2) (starRealDiagThird v 3) (starRealDiagThird v 5) (v 8) (0) (φ 2) (0) := by
    ext i j
    change starFirstOrderMatrix v φ (f i) (f j) = _
    fin_cases i <;> fin_cases j <;> 
      first | rfl | simp [f,starDirectTriplePhasePath,starDirectTriplePath,starFirstOrderMatrix,starFirstOrderOff,starRealDiagThird,
        Matrix.submatrix_apply,Complex.ofReal_add] <;> norm_num <;> ring
  apply starDirectTriple_shift_transfer v θ _ e f (fun _=>rfl) _ _
  · simpa only [Pi.zero_apply,neg_zero] using E 0
  · exact E θ
  · exact starDirectTriplePhase_shift_bound (starRealDiagThird v 2) (starRealDiagThird v 3) (starRealDiagThird v 5) (v 8) (0) (θ 2) (0) (starDirectThird_diag_one v hv 2) (starDirectThird_diag_one v hv 5) (hv 8) (by norm_num)

lemma starDirectTriple_actual_245 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    starDirectTripleShiftGap v θ ({2,4,5}:Finset (Fin 6))≤3*starDirectTripleBaseGap v θ ({2,4,5}:Finset (Fin 6)) := by
  let f : Fin 3→Fin 6 := ![4,5,2]
  let e : Fin 3≃({2,4,5}:Finset (Fin 6)) :=
    Equiv.ofBijective (fun i=>⟨f i,by fin_cases i <;> decide⟩) (by decide)
  have E (φ : Fin 6→ℝ) : (starFirstOrderMatrix v φ).submatrix f f =
      starDirectTriplePhasePath (starRealDiagThird v 4) (starRealDiagThird v 5) (starRealDiagThird v 2) (v 9) (0) (φ 4) (0) := by
    ext i j
    change starFirstOrderMatrix v φ (f i) (f j) = _
    fin_cases i <;> fin_cases j <;> 
      first | rfl | simp [f,starDirectTriplePhasePath,starDirectTriplePath,starFirstOrderMatrix,starFirstOrderOff,starRealDiagThird,
        Matrix.submatrix_apply,Complex.ofReal_add] <;> norm_num <;> ring
  apply starDirectTriple_shift_transfer v θ _ e f (fun _=>rfl) _ _
  · simpa only [Pi.zero_apply,neg_zero] using E 0
  · exact E θ
  · exact starDirectTriplePhase_shift_bound (starRealDiagThird v 4) (starRealDiagThird v 5) (starRealDiagThird v 2) (v 9) (0) (θ 4) (0) (starDirectThird_diag_one v hv 4) (starDirectThird_diag_one v hv 2) (hv 9) (by norm_num)

lemma starDirectTriple_actual_345 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    starDirectTripleShiftGap v θ ({3,4,5}:Finset (Fin 6))≤3*starDirectTripleBaseGap v θ ({3,4,5}:Finset (Fin 6)) := by
  let f : Fin 3→Fin 6 := ![5,4,3]
  let e : Fin 3≃({3,4,5}:Finset (Fin 6)) :=
    Equiv.ofBijective (fun i=>⟨f i,by fin_cases i <;> decide⟩) (by decide)
  have E (φ : Fin 6→ℝ) : (starFirstOrderMatrix v φ).submatrix f f =
      starDirectTriplePhasePath (starRealDiagThird v 5) (starRealDiagThird v 4) (starRealDiagThird v 3) (v 9) (v 11) (-(φ 4)) (-(φ 3)) := by
    ext i j
    change starFirstOrderMatrix v φ (f i) (f j) = _
    fin_cases i <;> fin_cases j <;> 
      first | rfl | simp [f,starDirectTriplePhasePath,starDirectTriplePath,starFirstOrderMatrix,starFirstOrderOff,starRealDiagThird,
        Matrix.submatrix_apply,Complex.ofReal_add] <;> norm_num <;> ring
  apply starDirectTriple_shift_transfer v θ _ e f (fun _=>rfl) _ _
  · simpa only [Pi.zero_apply,neg_zero] using E 0
  · exact E θ
  · exact starDirectTriplePhase_shift_bound (starRealDiagThird v 5) (starRealDiagThird v 4) (starRealDiagThird v 3) (v 9) (v 11) (-(θ 4)) (-(θ 3)) (starDirectThird_diag_one v hv 5) (starDirectThird_diag_one v hv 3) (hv 9) (hv 11)

end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Matrix
open scoped Matrix BigOperators
theorem starDirectTriple_shift_all (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ)
    (s : Finset (Fin 6)) (hs : s ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3) :
    starDirectTripleShiftGap v θ s≤3*starDirectTripleBaseGap v θ s := by
  have E : (Finset.univ : Finset (Fin 6)).powersetCard 3 = {{0,1,2},{0,1,3},{0,1,4},{0,1,5},{0,2,3},{0,2,4},{0,2,5},{0,3,4},{0,3,5},{0,4,5},{1,2,3},{1,2,4},{1,2,5},{1,3,4},{1,3,5},{1,4,5},{2,3,4},{2,3,5},{2,4,5},{3,4,5}} := by decide
  rw [E] at hs
  simp only [Finset.mem_insert,Finset.mem_singleton] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact starDirectTriple_actual_012 v hv θ
  · exact starDirectTriple_actual_013 v hv θ
  · exact starDirectTriple_actual_014 v hv θ
  · exact starDirectTriple_actual_015 v hv θ
  · exact starDirectTriple_actual_023 v hv θ
  · exact starDirectTriple_actual_024 v hv θ
  · exact starDirectTriple_actual_025 v hv θ
  · exact starDirectTriple_actual_034 v hv θ
  · exact starDirectTriple_actual_035 v hv θ
  · exact starDirectTriple_actual_045 v hv θ
  · exact starDirectTriple_actual_123 v hv θ
  · exact starDirectTriple_actual_124 v hv θ
  · exact starDirectTriple_actual_125 v hv θ
  · exact starDirectTriple_actual_134 v hv θ
  · exact starDirectTriple_actual_135 v hv θ
  · exact starDirectTriple_actual_145 v hv θ
  · exact starDirectTriple_actual_234 v hv θ
  · exact starDirectTriple_actual_235 v hv θ
  · exact starDirectTriple_actual_245 v hv θ
  · exact starDirectTriple_actual_345 v hv θ
end Astra2.BenzenoidFourAdjacent
namespace Astra2.BenzenoidFourAdjacent
open Polynomial Matrix
open scoped Matrix BigOperators
lemma starFourth_shift_coeff_bound (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    ((starThirdShiftedPoly v 0).det.coeff 3).re-((starThirdShiftedPoly v θ).det.coeff 3).re ≤
      3*(((starDegreeBase v 0).det.coeff 3).re-((starDegreeBase v θ).det.coeff 3).re) := by
  unfold starThirdShiftedPoly
  rw [starDegreeBase_firstOrder v 0,starDegreeBase_firstOrder v θ,
      Matrix.coeff_det_one_add_X_smul_eq_sum_minors,Matrix.coeff_det_one_add_X_smul_eq_sum_minors,
      Matrix.coeff_det_one_add_X_smul_eq_sum_minors,Matrix.coeff_det_one_add_X_smul_eq_sum_minors,
      Complex.re_sum,Complex.re_sum,Complex.re_sum,Complex.re_sum,
      ←Finset.sum_sub_distrib,←Finset.sum_sub_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum fun s hs=>starDirectTriple_shift_all v hv θ s hs

/- Fourth original radial determinant coefficient, without global Fourier
allocation. Each four-principal minor is a sum of products of physical
nonnegative 2-minors, apart from a common diagonal constant. Every
three-principal-minor rank-one correction is bounded by the local
complement/plain angular payment. -/
theorem starDegreeGap_fourth_direct (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) (θ : Fin 6→ℝ) :
    0≤((starDegreeGap v θ).coeff 4).re := by
  let Q := (starDegreeBase v 0).det-(starDegreeBase v θ).det
  let R := (∑ i, ((starDegreeBase v 0).updateRow i (fun _=>1)).det) -
    ∑ i, ((starDegreeBase v θ).updateRow i (fun _=>1)).det
  have q3 : 0≤(Q.coeff 3).re := by
    rw [show Q.coeff 3=((starDegreeBase v 0).det.coeff 3)-((starDegreeBase v θ).det.coeff 3)
      from Polynomial.coeff_sub _ _ _,Complex.sub_re]
    exact sub_nonneg.mpr (starThird_det_coeff_compare v hv θ)
  have q4 : 0≤(Q.coeff 4).re := by
    rw [show Q.coeff 4=((starDegreeBase v 0).det.coeff 4)-((starDegreeBase v θ).det.coeff 4)
      from Polynomial.coeff_sub _ _ _,Complex.sub_re]
    exact sub_nonneg.mpr (starFourth_det_coeff_compare v hv h0 h1 h2 θ)
  have HR : (R.coeff 2).re≤2*(Q.coeff 3).re := by
    have H := starFourth_shift_coeff_bound v hv θ
    rw [starThird_shift_det,starThird_shift_det,Polynomial.coeff_add,Polynomial.coeff_add,
      Polynomial.coeff_X_mul,Polynomial.coeff_X_mul] at H
    simp only [Q,R,Polynomial.coeff_sub,Complex.sub_re,Complex.add_re] at *
    linarith
  have E : starDegreeGap v θ = Q + Polynomial.C 3*(Polynomial.X*Q)-Polynomial.X^2*R := by
    unfold starDegreeGap
    dsimp only
    change (1+3*Polynomial.X)*Q-Polynomial.X^2*R=_
    rw [Polynomial.C_ofNat]
    ring
  rw [E,Polynomial.coeff_sub,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow_mul',Polynomial.coeff_X_mul]
  simp only [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero]
  norm_num <;> linarith

theorem starDegreeGap_zero_to_four_direct (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) (θ : Fin 6→ℝ) (n : ℕ) (hn : n≤4) :
    0≤((starDegreeGap v θ).coeff n).re := by
  by_cases h : n≤2
  · exact starDegreeGap_low_two_direct v hv θ n h
  · by_cases h' : n=3
    · rw [h'];exact starDegreeGap_third_direct v hv θ
    · have h'' : n=4 := by omega
      rw [h''];exact starDegreeGap_fourth_direct v hv h0 h1 h2 θ
end Astra2.BenzenoidFourAdjacent
namespace Astra2.ReciprocalMiddleHighLowCompactStandaloneV1
open Astra2.BenzenoidFourAdjacent
private theorem actual_radial_gap_literal (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) :
    (1+3*Polynomial.X)*((starDegreeBase v 0).det-(starDegreeBase v θ).det) -
      Polynomial.X^2*(∑ i, ((starDegreeBase v 0).updateRow i (fun _=>1)).det -
        ∑ i, ((starDegreeBase v θ).updateRow i (fun _=>1)).det) =
    starDegreeGap v θ := by
  unfold starDegreeGap
  dsimp only

theorem actual_middle_high_original_low_direct : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro v θ hn h7 h8 h9 h10 h11 h12 h0 h1 h2 A hA D hD n hk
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
  exact starDegreeGap_zero_to_four_direct v hn h0 h1 h2 θ n hk
end Astra2.ReciprocalMiddleHighLowCompactStandaloneV1

theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := Astra2.ReciprocalMiddleHighLowCompactStandaloneV1.actual_middle_high_original_low_direct
