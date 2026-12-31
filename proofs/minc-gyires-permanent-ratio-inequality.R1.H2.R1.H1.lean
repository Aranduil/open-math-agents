import OMAReductions.R_minc_gyires_permanent_ratio_inequality_R1_H2_R1
import Mathlib

-- Credit: @xiao212o
-- Lagrange interpolation at 0, 1 and 1/2, term by term.
-- Only after summing do we use invariance under exchanging rows.
open Finset Matrix
open scoped Matrix

namespace TwoRowPerm

lemma on_rows {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    X.permanent = ∑ σ : Equiv.Perm (Fin n), ∏ i, X i (σ i) := by
  exact (Matrix.permanent_transpose X).symm

lemma product_split {n : ℕ} {a b : Fin n} (h : a ≠ b) (f : Fin n → ℝ) :
    (∏ i, f i) = f a * (f b * ∏ i ∈ (univ.erase a).erase b, f i) := by
  have hb : b ∈ (univ.erase a : Finset (Fin n)) := mem_erase.mpr ⟨h.symm,mem_univ _⟩
  rw [Finset.mul_prod_erase _ f hb, Finset.mul_prod_erase _ f (mem_univ a)]

end TwoRowPerm

theorem OMA.solution : OMA.R_minc_gyires_permanent_ratio_inequality_R1_H2_R1.H1 := by
  intro n X a b h mix t
  let Y := X.submatrix (Equiv.swap a b) id
  have yperm : Y.permanent = X.permanent :=
    Matrix.permanent_permute_cols (Equiv.swap a b) X
  have interp : (mix t).permanent =
      (1-t)*(1-2*t) * X.permanent + t*(2*t-1) * Y.permanent +
        4*t*(1-t) * (mix (1/2)).permanent := by
    simp only [TwoRowPerm.on_rows, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    let S := (univ.erase a).erase b
    have rest (s : ℝ) : (∏ i ∈ S, mix s i (σ i)) = ∏ i ∈ S, X i (σ i) := by
      apply Finset.prod_congr rfl
      intro i hi
      obtain ⟨ib,hia⟩ := Finset.mem_erase.mp hi
      have ia := (Finset.mem_erase.mp hia).1
      simp only [mix, Matrix.of_apply, Equiv.swap_apply_of_ne_of_ne ia ib]
      ring
    have restY : (∏ i ∈ S, Y i (σ i)) = ∏ i ∈ S, X i (σ i) := by
      apply Finset.prod_congr rfl
      intro i hi
      obtain ⟨ib,hia⟩ := Finset.mem_erase.mp hi
      have ia := (Finset.mem_erase.mp hia).1
      simp only [Y, Matrix.submatrix_apply, id_eq, Equiv.swap_apply_of_ne_of_ne ia ib]
    rw [TwoRowPerm.product_split h (fun i => mix t i (σ i)),
        TwoRowPerm.product_split h (fun i => X i (σ i)),
        TwoRowPerm.product_split h (fun i => Y i (σ i)),
        TwoRowPerm.product_split h (fun i => mix (1/2) i (σ i))]
    rw [rest t, restY, rest (1/2)]
    simp only [mix, Matrix.of_apply, Y, Matrix.submatrix_apply, id_eq,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  rw [interp, yperm]
  ring
