import OMAReductions.R_oeis_a385881_R1_H2_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

theorem OMA.solution : OMA.R_oeis_a385881_R1_H2_R1.H3 := by
  classical
  intro G inst fg t R cover
  let T := Submodule.torsion ℤ G
  let F := G ⧸ T
  let d := Module.finrank ℤ F
  let b : F ≃ₗ[ℤ] (Fin d → ℤ) := (Module.finBasis ℤ F).equivFun
  let f : G →ₗ[ℤ] (Fin d → ℤ) := b.toLinearMap.comp T.mkQ
  have surj : Function.Surjective f :=
    b.surjective.comp T.mkQ_surjective
  let c := fun j i => ((f (R j) i : ℤ) : ZMod 2)
  have all : Function.Surjective c := by
    intro y
    obtain ⟨P,hP⟩ := surj (fun i => ((y i).val : ℤ))
    obtain ⟨j,Q,hQ⟩ := cover P
    refine ⟨j,?_⟩
    funext i
    have eq := congrArg (fun a => f a i) hQ
    change f (P - R j) i = f (Q + Q) i at eq
    rw [map_sub,map_add,Pi.sub_apply,Pi.add_apply,hP] at eq
    change (f (R j) i : ZMod 2) = y i
    have z : (2 : ZMod 2) = 0 := by decide
    rw [show f (R j) i = ((y i).val : ℤ) - 2*f Q i by linear_combination -eq]
    simp [z]
  have hd : d ≤ t := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    simpa [Fintype.card_fun,ZMod.card] using Fintype.card_le_of_surjective _ all
  rw [← rank_quotient_eq_of_le_torsion (show T ≤ Submodule.torsion ℤ G from le_rfl),
      ← Module.finrank_eq_rank]
  exact_mod_cast hd
