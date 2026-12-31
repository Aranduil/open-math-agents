import OMAStatements.S_mo_348073
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_348073.main := by
  intro B _ ⟨f, hf, h⟩
  obtain ⟨c, hc⟩ := h (Matrix.diagonal ![1, 2]) (by simp [Matrix.det_fin_two])
  have e1 : (![1, 0] : Fin 2 → ℝ) ≠ 0 := by
    intro h; have := congrFun h 0; simp at this
  have e2 : (![0, 1] : Fin 2 → ℝ) ≠ 0 := by
    intro h; have := congrFun h 1; simp at this
  have h1 := hc _ e1
  have hz : c = 0 := by
    have : f (Matrix.mulVec (Matrix.diagonal ![(1:ℝ), 2]) ![1, 0]) = f ![1, 0] := by
      congr 1; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [this] at h1; simpa using h1
  have h2 := hc _ e2
  rw [hz, add_zero] at h2
  have := hf h2
  have := congrFun this 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this
