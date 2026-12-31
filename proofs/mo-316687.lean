import OMAStatements.S_mo_316687
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.SchurComplement

open OMA.S_mo_316687
open Matrix
open scoped Matrix

namespace OMA.P_mo_316687

lemma realify_one (n : ℕ) : realify (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  rw [realify, ← fromBlocks_one]
  rw [fromBlocks_inj]
  have hre : (1 : Matrix (Fin n) (Fin n) ℂ).map Complex.re = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have him : (1 : Matrix (Fin n) (Fin n) ℂ).map Complex.im = 0 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  simp [hre, him]

lemma realify_mul {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℂ) :
    realify (U * V) = realify U * realify V := by
  simp only [realify, fromBlocks_multiply, fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;>
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply,
      Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im, neg_mul, mul_neg,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib] <;> ring

lemma realify_star {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) :
    realify (star U) = (realify U)ᵀ := by
  simp only [realify, fromBlocks_transpose, fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;>
    simp [Matrix.star_apply, Complex.star_def, Matrix.transpose_apply]

lemma realify_det {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (hU : U * star U = 1) :
    (realify U).det = 1 := by
  let A := (U.map Complex.re).map Complex.ofReal
  let B := (U.map Complex.im).map Complex.ofReal
  let T : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    fromBlocks 1 (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) 1 (-Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))
  let D : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    fromBlocks U 0 0 (U.map star)
  have hmap : (realify U).map Complex.ofReal = fromBlocks A (-B) B A := by
    rw [realify, fromBlocks_map, fromBlocks_inj]
    exact ⟨rfl, by ext i j; simp [B], rfl, rfl⟩
  have hT : T.det ≠ 0 := by
    dsimp [T]
    rw [det_fromBlocks_one₁₁, Matrix.one_mul]
    have hdiag : (-Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) -
        Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ) =
        diagonal (fun _ : Fin n => -Complex.I - Complex.I) := by
      ext i j
      by_cases h : i = j <;> simp [Matrix.one_apply, Matrix.diagonal_apply, h]
    rw [hdiag, det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi h
    have := congrArg Complex.im h
    norm_num at this
  have hinter : T * (realify U).map Complex.ofReal = D * T := by
    rw [hmap]
    simp only [T, D, fromBlocks_multiply, fromBlocks_inj, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> apply Complex.ext <;>
      simp [A, B, Complex.star_def, Complex.mul_re, Complex.mul_im] <;> ring
  have hD : D.det = 1 := by
    have hconj : U.map star = (star U)ᵀ := by
      ext i j
      rfl
    simpa only [D, det_fromBlocks_zero₂₁, hconj, det_transpose, det_mul, det_one]
      using congrArg Matrix.det hU
  have h := congrArg Matrix.det hinter
  rw [det_mul, det_mul, hD, one_mul] at h
  have hdet : ((realify U).map Complex.ofReal).det = 1 :=
    mul_left_cancel₀ hT (h.trans (mul_one _).symm)
  apply Complex.ofReal_injective
  simpa only [Complex.ofRealHom_eq_coe, Complex.ofReal_one] using
    ((Complex.ofRealHom.map_det (realify U)).trans hdet)

end OMA.P_mo_316687

open OMA.P_mo_316687

theorem OMA.solution : type_of% @OMA.S_mo_316687.main := by
  intro n
  refine ⟨?_, realify_one n, realify_mul, ?_⟩
  · intro U V h
    have hb := fromBlocks_inj.mp h
    ext i j
    apply Complex.ext
    · exact congrFun (congrFun hb.1 i) j
    · exact congrFun (congrFun hb.2.2.1 i) j
  · intro U hU
    have h := mem_unitaryGroup_iff.mp hU
    refine ⟨(mem_orthogonalGroup_iff (Fin n ⊕ Fin n) ℝ).mpr ?_, realify_det U h⟩
    rw [← realify_star, ← realify_mul, h, realify_one]
