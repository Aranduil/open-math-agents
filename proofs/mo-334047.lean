import OMAStatements.S_mo_334047
import Mathlib
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_334047.main := by
  intro K _ n
  refine ⟨fun x => ⟨∑ j, x j, ?_⟩, fun c => ⟨fun j => if j = 0 then c else 0, ?_⟩⟩
  all_goals
    ext i; simp [mulVec, dotProduct]

