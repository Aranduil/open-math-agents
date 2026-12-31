import OMAReductions.R_arxiv_2603_24915_R1_H1_R1_H3_R1_H3_R1
import Mathlib

/-!
# Construct the representation from coordinates on torsion
Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

The group law comes from composition on geometric points. The two-sided
inverse is supplied by the matrix of the inverse field automorphism.
-/
open WeierstrassCurve Matrix OMA.S_arxiv_2603_24915
open scoped Classical MatrixGroups
noncomputable section
namespace ResidualModel

abbrev G := Qbar ≃ₐ[ℚ] Qbar
abbrev act (E : WeierstrassCurve ℚ) (σ : G) : Points E →+ Points E :=
  Affine.Point.map (W' := E) σ.toAlgHom

theorem combine (E : WeierstrassCurve ℚ) (g h : G) (P : Points E) :
    act E (g * h) P = act E g (act E h P) := by
  cases P <;> rfl

theorem unit_act (E : WeierstrassCurve ℚ) (P : Points E) : act E 1 P = P := by
  cases P <;> rfl

variable {p : ℕ} [Fact p.Prime] {E : WeierstrassCurve ℚ}

theorem matrix_exists (e : (Fin 2 → ZMod p) →+ Points E)
    (h : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) (σ : G) :
    ∃ A : Matrix (Fin 2) (Fin 2) (ZMod p), ∀ v,
      act E σ (e v) = e (A *ᵥ v) := by
  have t (v) : p • act E σ (e v) = 0 := by
    rw [← map_nsmul,← map_nsmul,show p • v = 0 by ext i; simp [nsmul_eq_mul],
      map_zero,map_zero]
  choose f hf using fun v => (show ∃ w, e w = act E σ (e v) from h.2 _ (t v))
  let b : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
    { toFun := f
      map_zero' := h.1 (by rw [hf,map_zero,map_zero])
      map_add' := fun x y => h.1 (by rw [hf,map_add,map_add,map_add,hf,hf]) }
  refine ⟨LinearMap.toMatrix' (b.toZModLinearMap p),fun v => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  exact (hf v).symm

end ResidualModel
open ResidualModel

theorem OMA.solution : OMA.R_arxiv_2603_24915_R1_H1_R1_H3_R1_H3_R1.H4 := by
  intro p hp E e h
  have : Fact p.Prime := ⟨hp⟩
  choose m hm using matrix_exists e h
  have prod (σ τ : G) : m (σ * τ) = m σ * m τ := by
    apply Matrix.mulVec_injective
    funext v
    apply h.1
    rw [← hm,combine,hm,hm,mulVec_mulVec]
  have unit : m 1 = 1 := by
    apply Matrix.mulVec_injective
    funext v
    apply h.1
    rw [← hm,unit_act,one_mulVec]
  let r : G →* GL (Fin 2) (ZMod p) :=
    { toFun := fun σ => ⟨m σ,m σ⁻¹, by rw [← prod,mul_inv_cancel,unit],
           by rw [← prod,inv_mul_cancel,unit]⟩
      map_one' := Units.ext unit
      map_mul' := fun σ τ => Units.ext (prod σ τ) }
  exact ⟨r,hm⟩
