import OMAStatements.S_mo_84850
import Mathlib

open OMA.S_mo_84850

theorem OMA.solution : type_of% @OMA.S_mo_84850.main := by
  classical
  intro V G _ _ Γ _ he
  constructor
  · intro H
    obtain ⟨e⟩ := he
    have hn : e.val.1 ≠ e.val.2 := ne_of_gt e.property.1
    intro a b
    have h := congrFun (H.2
      (fun v => if v = e.val.2 then b⁻¹ else 1)
      (fun v => if v = e.val.1 then a else 1)
      (fun _ => 1)) e
    simpa [shift, hn, hn.symm] using h
  · intro hc
    letI : CommGroup G := { ‹Group G› with mul_comm := hc }
    constructor
    · intro f
      funext e
      simp [shift]
    · intro g h f
      funext e
      simp [shift, mul_assoc, mul_left_comm, mul_comm]
