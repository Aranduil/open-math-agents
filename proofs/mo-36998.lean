import OMAStatements.S_mo_36998
import Mathlib
open scoped ComplexOrder
open Matrix
 theorem OMA.solution : type_of% @OMA.S_mo_36998.main := by
  intro d T S
  constructor
  · intro h
    have H := h 1 1 (Matrix.PosSemidef.one)
    have K := H.submatrix (fun i : Fin d => ((0 : Fin 1), i))
    convert K using 1
    ext i j
    simp [Matrix.submatrix]
  · intro h n M hM
    have H := hM.kronecker h
    have he (z : ℂ) : (T - S) z = z • (T - S) 1 := by
      simpa using (T - S).map_smul z (1 : ℂ)
    have E : (fun (i j : Fin n × Fin d) => (T - S) (M i.1 j.1) i.2 j.2) = Matrix.kronecker M ((T - S) 1) := by
      ext i j
      rw [he]
      rfl
    rw [E]
    exact H
