import OMAStatements.S_mo_74053
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_74053.main := by
  unfold OMA.S_mo_74053.D
  refine ⟨fun x y => by positivity, fun x y => by simp [dist_comm], fun x y => ⟨fun h => ?_, by rintro rfl; simp⟩, fun x y z => ?_⟩
  · have := dist_nonneg (x := x 0) (y := y 0)
    have := dist_nonneg (x := x 1) (y := y 1)
    have := dist_nonneg (x := x 2) (y := y 2)
    have := dist_nonneg (x := x 3) (y := y 3)
    ext i; fin_cases i <;> simp <;> rw [← dist_le_zero] <;> linarith
  · linarith [dist_triangle (x 0) (y 0) (z 0), dist_triangle (x 1) (y 1) (z 1),
      dist_triangle (x 2) (y 2) (z 2), dist_triangle (x 3) (y 3) (z 3)]
