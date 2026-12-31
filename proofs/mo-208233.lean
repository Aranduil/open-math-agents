import OMAStatements.S_mo_208233
open Fin
open Finset

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_208233.main := by
  intro F _ a b c
  constructor
  · intro n hn ρ u lam hlam
    have hmem : (ρ (OMA.S_mo_208233.centralEmbed F a b c u) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) ∈ symplecticGroup (Fin n) F :=
      (ρ (OMA.S_mo_208233.centralEmbed F a b c u)).2
    rw [hlam] at hmem
    change (lam • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F)) * Matrix.J (Fin n) F *
        (lam • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F))ᵀ = Matrix.J (Fin n) F at hmem
    have hentry := congr_fun (congr_fun hmem (Sum.inl ⟨0, hn⟩)) (Sum.inr ⟨0, hn⟩)
    simp only [smul_mul, Matrix.mul_smul, transpose_smul, transpose_one,
      Matrix.one_mul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul, Matrix.J,
      fromBlocks_apply₁₂, Matrix.neg_apply, one_apply_eq] at hentry
    have hsq : lam ^ 2 = 1 := by
      linear_combination -hentry
    exact sq_eq_one_iff.mp hsq
  · intro A
    change A * Matrix.J (Fin 1) F * Aᵀ = Matrix.J (Fin 1) F ↔ A.det = 1
    have hdet : A.det =
        A (Sum.inl 0) (Sum.inl 0) * A (Sum.inr 0) (Sum.inr 0) -
        A (Sum.inl 0) (Sum.inr 0) * A (Sum.inr 0) (Sum.inl 0) := by
      let e : Fin 2 ≃ Fin 1 ⊕ Fin 1 :=
        { toFun := fun i => if i = 0 then Sum.inl 0 else Sum.inr 0
          invFun := fun x => match x with | Sum.inl _ => 0 | Sum.inr _ => 1
          left_inv := fun i => by fin_cases i <;> rfl
          right_inv := fun x => by rcases x with i | i <;> fin_cases i <;> rfl }
      rw [← det_reindex_self e.symm A, det_fin_two]
      simp [e, reindex_apply, submatrix_apply]
    rw [hdet]
    constructor
    · intro h
      have h01 := congr_fun (congr_fun h (Sum.inl 0)) (Sum.inr 0)
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, univ_unique, default_eq_zero,
        sum_singleton, Matrix.transpose_apply, Matrix.J,
        fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.zero_apply, one_apply_eq, Matrix.neg_apply] at h01
      linear_combination -h01
    · intro h
      ext x y
      rcases x with i | i <;> rcases y with j | j <;>
        obtain rfl : i = 0 := Subsingleton.elim i 0 <;>
        obtain rfl : j = 0 := Subsingleton.elim j 0 <;>
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, univ_unique, default_eq_zero,
          sum_singleton, Matrix.transpose_apply, Matrix.J,
          fromBlocks_apply₁₁, fromBlocks_apply₁₂,
          fromBlocks_apply₂₁, fromBlocks_apply₂₂,
          Matrix.zero_apply, one_apply_eq, Matrix.neg_apply]
      · ring
      · linear_combination -h
      · linear_combination h
      · ring
