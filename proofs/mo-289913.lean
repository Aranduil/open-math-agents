import OMAStatements.S_mo_289913
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_289913.main := by
  intro E _ _ _ I J K _ _ hK hIJ T ⟨_, hJ, hK'⟩ ⟨hI, _, hK''⟩
  have z x (h : inner ℝ (K x) (K x) = 0) : x = 0 := by simpa [inner_self_eq_zero.1 h] using (hK x).symm
  have m A (h : OMA.S_mo_289913.IsotropicOn A T) x (hx : x ∈ T) : A x ∈ Tᗮ :=
    (Submodule.mem_orthogonal' _ _).2 (h x hx)
  have a x : x ∈ Tᗮ := (Submodule.mem_orthogonal' _ _).2 fun u hu => by
    rw [z u (by simpa [hIJ] using hI _ (m J hJ u hu) _ (m K hK' u hu)), inner_zero_right]
  exact ⟨fun x y => by rw [z x (hK'' x (a x) _ (a _)), z y (hK'' y (a y) _ (a _))]⟩
