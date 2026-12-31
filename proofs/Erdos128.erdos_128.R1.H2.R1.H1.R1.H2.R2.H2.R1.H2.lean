import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H1_R1_H2_R2_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- An empty independent set already violates the strict size bound on an empty graph. -/

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R1_H2_R2_H2_R1.H2 := by
  intro V _ _ G _ hempty _ _ _ hbound
  have : IsEmpty V := not_nonempty_iff.mp hempty
  have hi : G.IsIndepSet (∅ : Set V) := by
    intro x hx
    exact (Set.notMem_empty _ hx).elim
  have h := hbound ∅ hi
  simp [Fintype.card_eq_zero] at h
