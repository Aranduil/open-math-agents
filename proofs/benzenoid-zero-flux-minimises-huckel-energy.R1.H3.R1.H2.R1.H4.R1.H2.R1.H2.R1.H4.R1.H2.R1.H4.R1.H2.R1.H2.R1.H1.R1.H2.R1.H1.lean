import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib
/-! Direct original first two radial coefficient comparisons via the actual 2×2 principal minors; credit @mrjohnson27 for the reciprocal reduction and @damred for the original radial split and direct proof. -/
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

namespace Astra2.ReciprocalMiddleNarrowFirstTwoV1
open Astra2.BenzenoidFourAdjacent
private theorem actual_radial_gap_literal (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) :
    (1+3*Polynomial.X)*((starDegreeBase v 0).det-(starDegreeBase v θ).det) -
      Polynomial.X^2*(∑ i, ((starDegreeBase v 0).updateRow i (fun _=>1)).det -
        ∑ i, ((starDegreeBase v θ).updateRow i (fun _=>1)).det) =
    starDegreeGap v θ := by
  unfold starDegreeGap
  dsimp only

theorem actual_middle_original_first_two : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  exact starDegreeGap_low_two_direct v hn θ n hk
end Astra2.ReciprocalMiddleNarrowFirstTwoV1

theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := Astra2.ReciprocalMiddleNarrowFirstTwoV1.actual_middle_original_first_two
