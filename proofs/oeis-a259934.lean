import OMAStatements.S_oeis_a259934
import Mathlib


open OMA.S_oeis_a259934

theorem OMA.solution : type_of% @OMA.S_oeis_a259934.main := by
  intro a _ hrec k hAP
  let x := a k
  let y := a (k + 1)
  let z := a (k + 2)
  have hy : y = x + d y := by
    dsimp [y, x]
    simpa using hrec (k + 1) (by omega)
  have hz : z = y + d z := by
    dsimp [z, y]
    simpa using hrec (k + 2) (by omega)
  have hAP' : x + z = 2 * y := by
    dsimp [x, y, z]
    exact hAP
  have hz_eq : z = y + d y := by omega
  have hdz : d z = d y := by
    have h : y + d z = y + d y := by
      calc
        y + d z = z := hz.symm
        _ = y + d y := hz_eq
    exact Nat.add_left_cancel h
  calc
    d (a (k + 1) + d (a (k + 1))) = d (y + d y) := by rfl
    _ = d z := by rw [hz_eq]
    _ = d y := hdz
    _ = d (a (k + 1)) := by rfl
