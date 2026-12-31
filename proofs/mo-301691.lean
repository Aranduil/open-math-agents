import OMAStatements.S_mo_301691
import Mathlib

open OMA.S_mo_301691

theorem iter_backward {R : Type} (n : ℕ) (y : ℕ → R) (k : ℕ) :
    (backward^[n] y) k = y (k + n) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [backward]
    congr 1

theorem OMA.solution : type_of% @OMA.S_mo_301691.main := by
  intro R _ s
  refine ⟨fun x => funext fun k => rfl, s.sup id + 1, by omega, fun n hn x => funext fun k => ?_⟩
  rw [iter_backward]
  simp only [projection, Pi.zero_apply]
  rw [if_neg]
  intro h
  have := Finset.le_sup (f := id) h
  simp only [id] at this
  omega
