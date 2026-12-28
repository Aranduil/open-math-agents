import OMAStatements.S_mo_354390
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_354390.main := by
  intro α _ hα n
  have : α ^ (n + 3) - 2 * α ^ (n + 2) + α ^ (n + 1) - α ^ n = 0 := by linear_combination α ^ n * hα
  refine Finset.prod_eq_zero (Finset.mem_Icc.2 ⟨?_, ?_⟩) (sub_self _) <;> rify <;> linarith [Int.floor_le (α ^ (n + 3)), Int.lt_floor_add_one (α ^ (n + 3)), Int.floor_le (α ^ (n + 2)), Int.lt_floor_add_one (α ^ (n + 2)), Int.floor_le (α ^ (n + 1)), Int.lt_floor_add_one (α ^ (n + 1)), Int.floor_le (α ^ n), Int.lt_floor_add_one (α ^ n)]
