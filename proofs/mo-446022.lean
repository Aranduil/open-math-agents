import OMAStatements.S_mo_446022
import Mathlib

namespace OMA_mo_446022

open OMA.S_mo_446022

private lemma norm_fin1 (y : EuclideanSpace ℝ (Fin 1)) : ‖y‖ = |y 0| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma cos_norm_isPositiveDefinite :
    IsPositiveDefinite (fun x : EuclideanSpace ℝ (Fin 1) => Real.cos ‖x‖) := by
  intro n x
  have h := (Matrix.posSemidef_vecMulVec_self_star (fun i => Real.cos (x i 0))).add
    (Matrix.posSemidef_vecMulVec_self_star (fun i => Real.sin (x i 0)))
  convert h using 1
  ext i j
  simp [norm_fin1, Real.cos_sub,Matrix.vecMulVec]

end OMA_mo_446022

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446022.main) := by
  intro hmain
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 1) => Real.cos ‖x‖) :=
    Real.continuous_cos.comp continuous_norm
  have hpd := hmain 1 (by norm_num) Real.cos (1 / 2) (by norm_num) (by norm_num)
    hcont OMA_mo_446022.cos_norm_isPositiveDefinite
  let e : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm ![1]
  have he0 : e 0 = 1 := rfl
  let t := Real.pi ^ 2
  let x : Fin 3 → EuclideanSpace ℝ (Fin 1) := ![0,t • e,-(t • e)]
  have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hpd 3 x)).2 (fun _ => 1)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos_neg : Real.cos (Real.sqrt 2 * Real.pi) < 0 := by
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h2 : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    exact Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith)
  have a : 0 ≤ t := sq_nonneg _
  have d : Real.sqrt t = Real.pi := Real.sqrt_sq hpi.le
  have f : Real.sqrt (t+t) = Real.sqrt 2 * Real.pi := by
    rw [← two_mul,Real.sqrt_mul (by norm_num),d]
  simp [dotProduct,Matrix.mulVec,Fin.sum_univ_three,x,OMA_mo_446022.norm_fin1,he0,
    -one_div,← Real.sqrt_eq_rpow,abs_of_nonneg a,abs_of_nonneg (add_nonneg a a),d,f] at hpsd
  linarith [Real.cos_le_one (Real.sqrt |-t-t|)]
