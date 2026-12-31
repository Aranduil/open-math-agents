import OMAStatements.S_mo_237041
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_237041.main := by
  intro n m t
  have : (fun (i : Fin n) (j : Fin m) => t^(i.val+j.val) : Matrix (Fin n) (Fin m) ℚ)
      = Matrix.vecMulVec (fun i : Fin n => t^i.val) (fun j : Fin m => t^j.val) := by
    ext i j; simp [Matrix.vecMulVec, pow_add]
  rw [this]
  exact Matrix.rank_vecMulVec_le _ _
