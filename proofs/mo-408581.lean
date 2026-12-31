import OMAStatements.S_mo_408581
import Mathlib

open OMA.S_mo_408581 in
theorem OMA.solution : type_of% @OMA.S_mo_408581.main := by
  have key : ∀ k ∈ Finset.Icc 1 7, ∀ x ∈ Finset.range 9, r k x = D k x := by
    decide +kernel
  intro k x h1 h7 h8
  exact key k (Finset.mem_Icc.2 ⟨h1, h7⟩) x (Finset.mem_range.2 (by omega))
