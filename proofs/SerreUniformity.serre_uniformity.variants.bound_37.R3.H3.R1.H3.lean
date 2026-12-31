import OMAReductions.R_SerreUniformity_serre_uniformity_variants_bound_37_R3_H3_R1
import Mathlib

/-!
# The two-dimensional full image has order divisible by p
Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
-/
open scoped MatrixGroups

theorem OMA.solution :
    OMA.R_SerreUniformity_serre_uniformity_variants_bound_37_R3_H3_R1.H3 := by
  intro p hp V _ _ nonempty
  obtain ⟨b⟩ := nonempty
  let e : (Fin 2 → ZMod p) ≃ₗ[ZMod p] V := b.toLinearEquiv (ZMod.map_smul b)
  let h : GL (Fin 2) (ZMod p) ≃* (V ≃ₗ[ZMod p] V) :=
    (Matrix.GeneralLinearGroup.toLin.trans
      (LinearMap.GeneralLinearGroup.congrLinearEquiv e)).trans
        (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod p) V)
  rw [← Nat.card_congr h.toEquiv,Matrix.card_GL_field,Fin.prod_univ_two,ZMod.card]
  apply dvd_mul_of_dvd_right
  exact Nat.dvd_sub (dvd_pow_self _ (by decide : 2 ≠ 0)) (dvd_pow_self _ (by decide : (1 : Fin 2).val ≠ 0))
