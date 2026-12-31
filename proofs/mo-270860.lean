import OMAStatements.S_mo_270860

open OMA.S_mo_270860

theorem OMA.solution : type_of% @OMA.S_mo_270860.main := by
  intro a b ha lam hlam
  dsimp
  constructor
  · intro h
    have h0 := congrFun h 0
    simp at h0
    exact ha h0
  · ext i
    fin_cases i
    · simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hi := Complex.I_sq
      linear_combination (a : ℂ) * b * hi - hlam