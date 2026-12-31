import Mathlib

/-!
# Symmetric-group characters of tensor powers and Lie-invariant tensors

Source: https://mathoverflow.net/questions/300043
Credit: @treybeathard-jpg

Tensor powers are written in their word basis. The permutation acts
by moving tensor slots. For an infinitesimal action matrix B, sum its
actions in each individual slot. The intersection of the kernels of
these matrices for generators of a Lie algebra is its invariant
tensor space. The proof checks these kernels are stable under the
symmetric group, checks the weighted tensor trace, and applies
character averaging to the full tensor and invariant representations.
For a semisimple Lie algebra choose its adjoint action matrices.
-/

namespace OMA.S_mo_300043

open scoped Matrix
open scoped Classical
open CategoryTheory

universe w

abbrev Word (I : Type) (D : Type) := I → D
abbrev Coeff (I : Type) (D : Type) := Word I D → ℂ

variable {I : Type} {D : Type} [Fintype I] [Fintype D]

noncomputable def permMat (σ : Equiv.Perm I) : Matrix (Word I D) (Word I D) ℂ := by
  classical
  exact fun x y => if y = x ∘ σ then 1 else 0

def tensorMat (A : Matrix D D ℂ) : Matrix (Word I D) (Word I D) ℂ :=
  fun x y => ∏ i, A (x i) (y i)

noncomputable def diagonalAction (B : Matrix D D ℂ) : Matrix (Word I D) (Word I D) ℂ := by
  classical
  exact fun x y => ∑ i, if ∀ j, j ≠ i → x j = y j then B (x i) (y i) else 0

noncomputable def fixedTensors {J : Type w} (B : J → Matrix D D ℂ) :
    Submodule ℂ (Coeff I D) :=
  ⨅ b, LinearMap.ker ((diagonalAction (I := I) (B b)).mulVecLin)

def place (σ : Equiv.Perm I) : Module.End ℂ (Coeff I D) where
  toFun f := fun x => f (x ∘ σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def placeRep : Representation ℂ (Equiv.Perm I) (Coeff I D) where
  toFun := place
  map_one' := by
    ext f x
    rfl
  map_mul' σ τ := by
    ext f x
    rfl

noncomputable def restrictRep {J : Type w} (B : J → Matrix D D ℂ)
    (h : ∀ σ (v : Coeff I D), v ∈ fixedTensors B → place σ v ∈ fixedTensors B) :
    Representation ℂ (Equiv.Perm I) (fixedTensors (I := I) B) where
  toFun σ := (place σ).restrict (h σ)
  map_one' := by
    ext v
    exact rfl
  map_mul' σ τ := by
    ext v
    exact rfl

/-- The fixed subspace inherits the place action, and the resulting
character gives all multiplicities by the character scalar product. -/
theorem main :
    ∀ (I : Type) (D : Type) [Fintype I] [Fintype D],
      (∀ (σ : Equiv.Perm I) (A : Matrix D D ℂ),
        (permMat (D := D) σ * tensorMat A).trace =
          ∑ w : Word I D, ∏ i, A (w (σ i)) (w i)) ∧
      (∀ σ : Equiv.Perm I, (FDRep.of (placeRep (I := I) (D := D))).character σ =
        ∑ x : Word I D, if x = x ∘ σ then 1 else 0) ∧
      (∀ V : FDRep ℂ (Equiv.Perm I),
        (Nat.card (Equiv.Perm I) : ℂ)⁻¹ *
          ∑ σ, (FDRep.of (placeRep (I := I) (D := D))).character σ * V.character σ⁻¹ =
          Module.finrank ℂ (V ⟶ FDRep.of (placeRep (I := I) (D := D)))) ∧
      (∀ (J : Type w) (B : J → Matrix D D ℂ),
        ∃ h : ∀ σ (v : Coeff I D), v ∈ fixedTensors B → place σ v ∈ fixedTensors B,
          ∀ V : FDRep ℂ (Equiv.Perm I),
            (Nat.card (Equiv.Perm I) : ℂ)⁻¹ *
              ∑ σ, (FDRep.of (restrictRep B h)).character σ * V.character σ⁻¹ =
              Module.finrank ℂ (V ⟶ FDRep.of (restrictRep B h))) := by
  sorry

end OMA.S_mo_300043
