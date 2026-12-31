import OMAStatements.S_mo_460923
import Mathlib

/-!
The statement is false. Take n = 2, A = !![0, -4; 1/4, 0] (det 1) and M = diag(4, 1/4)
(positive definite, det 1). Then A M Aᵀ = M, so M⁻¹ (A M Aᵀ) = 1 has roots 1, 1 and the
right side is 0, while A Aᵀ = diag(16, 1/16) has roots 16, 1/16 and the left side is
positive since log 16 ≠ 0.
-/

open Matrix OMA.S_mo_460923 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460923.main) := by
  intro h
  have key : ∀ a b : ℝ,
      ((Matrix.diagonal ![a, b]).charpoly.roots.map (fun t => Real.log t ^ 2)).sum =
        Real.log (![a, b] 0) ^ 2 + Real.log (![a, b] 1) ^ 2 := by
    intro a b
    rw [Matrix.charpoly_diagonal, Fin.prod_univ_two,
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Multiset.map_add,
      Multiset.map_singleton, Multiset.map_singleton, Multiset.sum_add,
      Multiset.sum_singleton, Multiset.sum_singleton]
  let A : Mat 2 := !![0,-4;1/4,0]
  let M : Mat 2 := diagonal ![4,1/4]
  have hd : M.det = 1 := by norm_num [M,det_diagonal,Fin.prod_univ_two]
  have hp : M.PosDef := PosDef.diagonal (Fin.forall_fin_two.2 ⟨by norm_num,by norm_num⟩)
  have H := h 2 A M (by norm_num [A,det_fin_two_of]) ⟨hp,hd⟩
  have hN : A * M * A.transpose = M := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A,M,mul_apply,Fin.sum_univ_two,diagonal_apply,vecMul,dotProduct]
  have hD : A * A.transpose = diagonal ![16,1/16] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A,mul_apply,Fin.sum_univ_two,diagonal_apply]
  have h1 : (1 : Mat 2) = diagonal ![1,1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hN,mul_one,hD,distance,distance,inv_one,one_mul,
    nonsing_inv_mul _ (by rw [hd]; exact isUnit_one),h1,key,key] at H
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 16)
  apply not_le.mpr (div_pos (Real.sqrt_pos.2
    (add_pos_of_pos_of_nonneg (pow_pos hl 2) (sq_nonneg (Real.log (![16,1/16] 1))))) two_pos) _
  simpa using H
