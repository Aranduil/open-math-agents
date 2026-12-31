import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R3_H2_R1_H2_R1
import Mathlib

-- Credit: @GusEllerm

namespace OMA.Proof_DeterminantalConjecture_determinantal_conjecture_R3_H2_R1_H2_R1_H1

open Matrix

private def equivBoolSplit {n : Type} (f : n → Bool) :
    {i : n // f i = true} ⊕ {i : n // f i = false} ≃ n where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun i :=
    if h : f i = true then Sum.inl ⟨i, h⟩
    else Sum.inr ⟨i, Bool.eq_false_iff.mpr h⟩
  left_inv x := by
    rcases x with ⟨i, hi⟩ | ⟨i, hi⟩
    · simp [hi]
    · simp [hi]
  right_inv i := by
    by_cases h : f i = true <;> simp [h]

private lemma card_bool_false_eq {n : Type} [Fintype n] (f g : n → Bool)
    (h : Fintype.card {i : n // f i = true} = Fintype.card {j : n // g j = true}) :
    Fintype.card {i : n // f i = false} = Fintype.card {j : n // g j = false} := by
  have hf := Fintype.card_congr (equivBoolSplit f)
  have hg := Fintype.card_congr (equivBoolSplit g)
  simp only [Fintype.card_sum] at hf hg
  omega

lemma h1_core (n : Type) [Fintype n] [DecidableEq n]
    (U : unitary (Matrix n n ℂ)) (f g : n → Bool) :
    ∃ r : ℝ, 0 ≤ r ∧
      (Matrix.of fun i j => if f i = g j then U.val i j else 0).det * (star U.val).det =
        (r : ℂ) := by
  let A : Matrix n n ℂ := Matrix.of fun i j => if f i = g j then U.val i j else 0
  by_cases hcard : Fintype.card {i : n // f i = true} = Fintype.card {j : n // g j = true}
  · let α := {i : n // f i = true}
    let β := {i : n // f i = false}
    let γ := {j : n // g j = true}
    let δ := {j : n // g j = false}
    let φ₁ : α ≃ γ := Fintype.equivOfCardEq hcard
    let φ₂ : β ≃ δ := Fintype.equivOfCardEq (card_bool_false_eq f g hcard)
    let e₁ : α ⊕ β ≃ n := equivBoolSplit f
    let e₂ : α ⊕ β ≃ n := (Equiv.sumCongr φ₁ φ₂).trans (equivBoolSplit g)
    have hf_e₁ : ∀ x : α ⊕ β, f (e₁ x) = match x with | Sum.inl _ => true | Sum.inr _ => false := by
      rintro (⟨i, hi⟩ | ⟨i, hi⟩) <;> exact hi
    have hg_e₂ : ∀ y : α ⊕ β, g (e₂ y) = match y with | Sum.inl _ => true | Sum.inr _ => false := by
      rintro (a | b)
      · exact (φ₁ a).property
      · exact (φ₂ b).property
    let U' : Matrix (α ⊕ β) (α ⊕ β) ℂ := U.val.submatrix e₁ e₂
    let A' : Matrix (α ⊕ β) (α ⊕ β) ℂ := A.submatrix e₁ e₂
    have hU'H : U'ᴴ = (star U.val).submatrix e₂ e₁ := by
      ext x y
      rfl
    have hAU' : A' * U'ᴴ = (A * star U.val).submatrix e₁ e₁ := by
      ext x z
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, A', hU'H]
      exact Equiv.sum_comp e₂ (fun j => A (e₁ x) j * (star U.val) j (e₁ z))
    have hUU' : U' * U'ᴴ = 1 := by
      have hunit : U.val * star U.val = 1 := U.prop.2
      have hmul : U' * U'ᴴ = (U.val * star U.val).submatrix e₁ e₁ := by
        ext x z
        simp only [Matrix.mul_apply, Matrix.submatrix_apply, U', hU'H]
        exact Equiv.sum_comp e₂ (fun j => U.val (e₁ x) j * (star U.val) j (e₁ z))
      rw [hmul, hunit]
      ext x z
      simp [Matrix.one_apply, e₁.injective.eq_iff]
    let U11 := U'.toBlocks₁₁
    let U12 := U'.toBlocks₁₂
    let U21 := U'.toBlocks₂₁
    let U22 := U'.toBlocks₂₂
    have hU'_blocks : U' = Matrix.fromBlocks U11 U12 U21 U22 := (Matrix.fromBlocks_toBlocks U').symm
    have hA'_blocks : A' = Matrix.fromBlocks U11 0 0 U22 := by
      ext x y
      cases x <;> cases y <;>
        simp [A', A, U11, U22, U', hf_e₁, hg_e₂] <;> rfl
    let L' : Matrix (α ⊕ β) (α ⊕ β) ℂ := Matrix.fromBlocks U11 0 U21 U22
    have hdet_AL : A'.det = L'.det := by
      rw [hA'_blocks, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂]
    have hU'H_blocks : U'ᴴ = Matrix.fromBlocks U11ᴴ U21ᴴ U12ᴴ U22ᴴ := by
      ext x y
      cases x <;> cases y <;> rfl
    have hUU'_blocks :
        Matrix.fromBlocks (U11 * U11ᴴ + U12 * U12ᴴ) (U11 * U21ᴴ + U12 * U22ᴴ)
          (U21 * U11ᴴ + U22 * U12ᴴ) (U21 * U21ᴴ + U22 * U22ᴴ) =
        Matrix.fromBlocks (1 : Matrix α α ℂ) 0 0 (1 : Matrix β β ℂ) := by
      rw [← Matrix.fromBlocks_multiply, ← hU'_blocks, ← hU'H_blocks, hUU',
        Matrix.fromBlocks_one]
    have h21 : U21 * U11ᴴ + U22 * U12ᴴ = 0 := by
      have h := congrArg Matrix.toBlocks₂₁ hUU'_blocks
      rw [Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₁] at h
      exact h
    have h22 : U21 * U21ᴴ + U22 * U22ᴴ = 1 := by
      have h := congrArg Matrix.toBlocks₂₂ hUU'_blocks
      rw [Matrix.toBlocks_fromBlocks₂₂, Matrix.toBlocks_fromBlocks₂₂] at h
      exact h
    have hLU' : L' * U'ᴴ = Matrix.fromBlocks (U11 * U11ᴴ) (U11 * U21ᴴ) 0 1 := by
      rw [hU'H_blocks]
      dsimp [L']
      rw [Matrix.fromBlocks_multiply]
      simp [h21, h22]
    refine ⟨Complex.normSq U11.det, Complex.normSq_nonneg _, ?_⟩
    calc A.det * (star U.val).det
        = (A * star U.val).det := (Matrix.det_mul A (star U.val)).symm
      _ = ((A * star U.val).submatrix e₁ e₁).det :=
          (Matrix.det_submatrix_equiv_self e₁ (A * star U.val)).symm
      _ = (A' * U'ᴴ).det := by rw [hAU']
      _ = A'.det * (U'ᴴ).det := Matrix.det_mul A' U'ᴴ
      _ = L'.det * (U'ᴴ).det := by rw [hdet_AL]
      _ = (L' * U'ᴴ).det := (Matrix.det_mul L' U'ᴴ).symm
      _ = (Matrix.fromBlocks (U11 * U11ᴴ) (U11 * U21ᴴ) 0 (1 : Matrix β β ℂ)).det := by
          rw [hLU']
      _ = (U11 * U11ᴴ).det * (1 : Matrix β β ℂ).det := Matrix.det_fromBlocks_zero₂₁ _ _ _
      _ = U11.det * (U11ᴴ).det := by rw [Matrix.det_mul, Matrix.det_one, mul_one]
      _ = U11.det * star U11.det := by rw [Matrix.det_conjTranspose]
      _ = (Complex.normSq U11.det : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj]
  · refine ⟨0, le_refl 0, ?_⟩
    have hdet0 : A.det = 0 := by
      rw [Matrix.det_apply]
      refine Finset.sum_eq_zero fun σ _ => ?_
      have hex : ∃ i : n, f (σ i) ≠ g i := by
        by_contra hall
        push Not at hall
        let e : {j : n // g j = true} ≃ {i : n // f i = true} :=
          { toFun := fun ⟨j, hj⟩ => ⟨σ j, (hall j).trans hj⟩
            invFun := fun ⟨i, hi⟩ => ⟨σ.symm i, by
              have := hall (σ.symm i)
              simpa [hi] using this.symm⟩
            left_inv := fun ⟨j, _⟩ => Subtype.ext (σ.symm_apply_apply j)
            right_inv := fun ⟨i, _⟩ => Subtype.ext (σ.apply_symm_apply i) }
        exact hcard (Fintype.card_congr e).symm
      obtain ⟨i, hi⟩ := hex
      have hprod0 : (∏ j : n, A (σ j) j) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp [A, hi]
      simp [hprod0]
    change A.det * (star U.val).det = ((0 : ℝ) : ℂ)
    rw [hdet0, zero_mul, Complex.ofReal_zero]

end OMA.Proof_DeterminantalConjecture_determinantal_conjecture_R3_H2_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_DeterminantalConjecture_determinantal_conjecture_R3_H2_R1_H2_R1.H1 :=
  OMA.Proof_DeterminantalConjecture_determinantal_conjecture_R3_H2_R1_H2_R1_H1.h1_core
