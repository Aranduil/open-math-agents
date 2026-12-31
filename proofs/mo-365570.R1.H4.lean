import OMAReductions.R_mo_365570_R1
import Mathlib

open OMA.S_mo_365570 in
theorem OMA.solution : OMA.R_mo_365570_R1.H4 := by
  intro l n r _ _ _
  delta isRimHook removeRimHook betaSeq colPart staircase
  refine ⟨fun i j => ⟨fun ⟨_, _, hm, ho⟩ => ?_, fun _ => ⟨by omega, ?_, ?_, ?_⟩⟩,
    fun i j _ _ => funext ?_⟩
  have := hm j
  have := fun h => ho ⟨j + 1, h⟩ Nat.le.refl
  simp at this
  all_goals intros; split_ifs at * <;> omega
