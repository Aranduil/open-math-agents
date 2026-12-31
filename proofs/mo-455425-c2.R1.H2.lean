import OMAReductions.R_mo_455425_c2_R1

open OMA.S_mo_455425_c2

theorem OMA.solution : OMA.R_mo_455425_c2_R1.H2 := by
  intro f g ⟨σ, τ, hσ, hτ, hfree⟩
  refine ⟨τ, σ, hτ, hσ, ?_⟩
  rw [Set.pair_comm]
  exact hfree
