import OMAStatements.S_mo_315192
import Mathlib

open scoped Manifold ContDiff in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315192.main) := by
  intro h
  obtain ⟨e⟩ := h 0 (EuclideanSpace ℝ (Fin 0)) ℤ (fun _ => 0) isometry_subsingleton
    (fun P hP _ => ⟨ContinuousMap.const _ 0, fun m => Subsingleton.elim _ _⟩)
  obtain ⟨H⟩ := e.left_inv
  have hz : ∀ z : ℤ, e.invFun (e.toFun z) = z := by
    intro z
    have hc : Continuous (fun t : unitInterval => H (t, z)) :=
      H.continuous.comp (continuous_id.prodMk continuous_const)
    have h3 := PreconnectedSpace.constant inferInstance hc (x := 0) (y := 1)
    rwa [H.apply_zero, H.apply_one] at h3
  have h0 := hz 0
  rw [Subsingleton.elim (e.toFun 0) (e.toFun 1), hz 1] at h0
  exact one_ne_zero h0
