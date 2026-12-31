import OMAStatements.S_mo_422347
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_422347.main := by
  intro X _ _ _ _
  let Q := Antisymmetrization X (· ≤ ·)
  let q : X → Q := toAntisymmetrization (· ≤ ·)
  obtain ⟨t, ht, he⟩ := extend_partialOrder (α := Q) (· ≤ ·)
  letI := ht
  refine ⟨fun x y => t (q x) (q y), ?_, ?_, ?_, ?_, ⟨isClosed_discrete _, isOpen_discrete _⟩⟩
  · tauto
  · intro x y
    exact total_of t _ _
  · intro x y h
    exact he _ _ h
  · intro x y h hyx
    have eq : q x = q y := antisymm_of t (he _ _ h.le) hyx
    exact h.not_ge (show q y ≤ q x by rw [eq])
