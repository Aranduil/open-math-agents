import OMAStatements.S_mo_125564
import Mathlib

open OMA.S_mo_125564

theorem OMA.solution : type_of% @OMA.S_mo_125564.main := by
  constructor
  · intro μ ν h
    have h00 := h 0 0
    have h01 := h 0 1
    have h10 := h 1 0
    have h11 := h 1 1
    have e1 : (Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun p => p.1 < p.2) = {(0, 1)} := by decide
    rw [e1, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Finset.prod_singleton, Fin.prod_univ_two, Fintype.prod_prod_type]
    field_simp
    simp only [Real.cos_sub, Real.sin_sub]
    ring
  · intro μ ν h
    have h00 := h 0 0
    have h01 := h 0 1
    have h02 := h 0 2
    have h10 := h 1 0
    have h11 := h 1 1
    have h12 := h 1 2
    have h20 := h 2 0
    have h21 := h 2 1
    have h22 := h 2 2
    have e1 : (Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p => p.1 < p.2)
        = {(0, 1), (0, 2), (1, 2)} := by decide
    rw [e1, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.prod_singleton, Fin.prod_univ_three, Fintype.prod_prod_type, Prod.mk.injEq,
      Fin.isValue, true_and, false_and, or_false, not_false_eq_true, zero_ne_one, one_ne_zero,
      and_false, zero_ne_one, Fin.reduceEq]
    field_simp
    simp only [Real.cos_sub, Real.sin_sub]
    ring
