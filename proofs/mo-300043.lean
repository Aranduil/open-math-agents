import OMAStatements.S_mo_300043

open OMA.S_mo_300043
open scoped Matrix Classical
open CategoryTheory

universe w

variable {I D : Type} [Fintype I] [Fintype D]

private theorem perm_mul (σ : Equiv.Perm I) (A : Matrix (Word I D) (Word I D) ℂ)
    (x y : Word I D) : (permMat (D := D) σ * A : Matrix (Word I D) (Word I D) ℂ) x y = A (x ∘ σ) y := by
  classical
  simp [Matrix.mul_apply, permMat, ite_mul]

private theorem mul_perm (σ : Equiv.Perm I) (A : Matrix (Word I D) (Word I D) ℂ)
    (x y : Word I D) : (A * permMat (D := D) σ : Matrix (Word I D) (Word I D) ℂ) x y = A x (y ∘ σ.symm) := by
  classical
  have he (z : Word I D) : y = z ∘ σ ↔ z = y ∘ σ.symm := by
    constructor
    · intro h
      funext i
      have h' := congrFun h (σ.symm i)
      simpa using h'.symm
    · intro h
      funext i
      rw [h]
      simp
  simp [Matrix.mul_apply, permMat, mul_ite, he]

private theorem tensor_trace (σ : Equiv.Perm I) (A : Matrix D D ℂ) :
    (permMat (D := D) σ * tensorMat A).trace =
      ∑ w : Word I D, ∏ i, A (w (σ i)) (w i) := by
  simp [Matrix.trace, Matrix.diag, perm_mul, tensorMat]

private theorem commute_diagonal (σ : Equiv.Perm I) (B : Matrix D D ℂ) :
    Commute (permMat (D := D) σ) (diagonalAction B) := by
  classical
  show permMat σ * diagonalAction B = diagonalAction B * permMat σ
  ext x y
  rw [perm_mul, mul_perm]
  change (∑ i, if ∀ j, j ≠ i → x (σ j) = y j then B (x (σ i)) (y i) else 0) = _
  unfold diagonalAction
  refine Fintype.sum_equiv σ _ _ (fun i => ?_)
  have he : (∀ j, j ≠ i → x (σ j) = y j) ↔
      (∀ j, j ≠ σ i → x j = (y ∘ σ.symm) j) := by
    constructor
    · intro h j hj
      have hi : σ.symm j ≠ i := by
        intro e
        apply hj
        simpa using congrArg σ e
      simpa using h (σ.symm j) hi
    · intro h j hj
      simpa using h (σ j) (fun e => hj (σ.injective e))
  simp [he]

private theorem place_mulVec (σ : Equiv.Perm I) (f : Coeff I D) :
    place σ f = permMat σ *ᵥ f := by
  classical
  funext w
  simp [place, permMat, Matrix.mulVec, dotProduct, ite_mul]

private theorem fixed_stable {J : Type w} (B : J → Matrix D D ℂ)
    (σ : Equiv.Perm I) (v : Coeff I D) (hv : v ∈ fixedTensors B) :
    place σ v ∈ fixedTensors B := by
  simp only [fixedTensors, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
  intro b
  rw [place_mulVec, Matrix.mulVec_mulVec,
    (commute_diagonal (I := I) σ (B b)).symm.eq, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]


theorem OMA.solution : type_of% @OMA.S_mo_300043.main := by
  intro I D _ _
  let : Invertible (Nat.card (Equiv.Perm I) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  refine ⟨tensor_trace, ?_, ?_, ?_⟩
  · intro σ
    change LinearMap.trace ℂ (Coeff I D) (place σ) = _
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Word I D))]
    simp [Matrix.trace, Matrix.diag, place,
      Pi.single_apply, eq_comm]
  · intro V
    exact FDRep.scalar_product_char_eq_finrank_equivariant _ _
  · intro J B
    refine ⟨fixed_stable B, ?_⟩
    intro V
    exact FDRep.scalar_product_char_eq_finrank_equivariant _ _

