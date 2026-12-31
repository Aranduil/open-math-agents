import OMAStatements.S_mo_363320
import Mathlib

open Filter

theorem OMA.solution : type_of% @OMA.S_mo_363320.main := by
  intro 𝕜 A ι _ _ _ _ _ _ _ T hT hAssoc
  let L : A → A → (A →L[𝕜] A) := fun a b =>
    (T a b).mkContinuous (‖a‖ * ‖b‖) (hT a b)
  refine ⟨L, fun a b x => rfl, fun a b => ?_, ?_, ?_⟩
  · exact LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) _
  · aesop
  · intro e f
    refine ⟨?_, Iff.rfl⟩
    rw [isBounded_iff_forall_norm_le]
    simp
